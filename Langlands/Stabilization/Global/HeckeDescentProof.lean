import Langlands.Stabilization.Global.HeckeInterpolation

/-! # From spherical level expansions to global Hecke classes -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter
open scoped Classical
open Langlands.Global

namespace Langlands.Stabilization.Global.HeckeSpectrum

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {U : HeckeSpectrum F G} {D : HeckeData F G}
  {S T V W : Finset (FinitePlace F)} {I : D.space →ₗ[ℂ] ℂ} {P Q : U.LevelParts D}

omit [IsAffine G.X.left] in
private def pullBasis (i : S ⊆ T) (b : U.BasisTest T) : U.BasisTest S :=
  ⟨b.v, fun hv => b.outside (i hv), b.g, b.reps, b.transversal⟩

private def pull (i : S ⊆ T) (h : U.SphericalTest T) : U.SphericalTest S :=
  h.map fun w => (w.1, w.2.map (pullBasis i))

private theorem pull_convolve (i : S ⊆ T) (h : U.SphericalTest T)
    (f : AdelicGroupPoints F G → ℂ) : convolve (pull i h) f = convolve h f := by
  have word (w : List (U.BasisTest T)) :
      (w.map (pullBasis i)).foldr BasisTest.apply f = w.foldr BasisTest.apply f := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [List.map_cons, List.foldr_cons, List.foldr_cons, ih]
      rfl
  simp [convolve, pull, Function.comp_def, word]

private theorem pull_transform (i : S ⊆ T) (h : U.SphericalTest T) (a : U.CAAt D S) :
    transform (pull i h) a.val = transform h (restrict i a).val := by
  simp only [transform, pull, List.map_map, Function.comp_def]
  rfl

/-- This comparison allows both the excluded sets and the expansions to differ. -/
theorem ExpandsAt.map_restrict_eq (e : ExpandsAt V I P) (d : ExpandsAt W I Q)
    (hs : V ⊆ S) (ht : W ⊆ T) (i : S ⊆ T)
    (f : D.atLevel U.K S) (g : D.atLevel U.K T) (eq : f.val = g.val) :
    Finsupp.mapDomain (restrict (U := U) (D := D) i) (P S f) = Q T g := by
  let q := restrict (U := U) (D := D) i
  ext c
  obtain ⟨h, y, hy, hI, hv⟩ := d.project ht g id c _ ((P S f).support.finite_toSet.image q)
  rw [Finsupp.mapDomain_id] at hI
  obtain ⟨x, hx, hxv⟩ := e.eigen S hs f (pull i h)
  have xy : includeLevel x = includeLevel y := by
    apply Subtype.ext
    exact hx.trans ((pull_convolve i h _).trans ((congrArg (convolve h) eq).trans hy.symm))
  have sub : (P S x).support ⊆ (P S f).support := by
    intro a ha
    rw [Finsupp.mem_support_iff, hxv] at ha
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul ha)
  rw [← hI, ← xy, ← e.total S hs x, Finsupp.sum_of_support_subset _ sub _ (by simp),
    Finsupp.mapDomain_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have sel := hv (q a) ⟨a, ha, rfl⟩
  rw [hxv, pull_transform, Finsupp.single_apply]
  by_cases he : restrict i a = c <;> simp [q, he] at sel <;> simp [sel, he]

theorem ExpandsAt.coherent (e : ExpandsAt V I P) : Coherent V P :=
  fun _ _ hs i => e.map_restrict_eq e hs (hs.trans i) i

theorem ExpandsAt.unique_level (e : ExpandsAt V I P) (d : ExpandsAt W I Q)
    (hs : V ⊆ S) (ht : W ⊆ S) : P S = Q S := by
  apply LinearMap.ext
  intro f
  have eq := e.map_restrict_eq d hs ht (Finset.Subset.refl S) f f rfl
  change Finsupp.mapDomain id (P S f) = Q S f at eq
  rwa [Finsupp.mapDomain_id] at eq

theorem classOf_restrict (i : S ⊆ T) (a : U.CAAt D S) :
    classOf (restrict i a) = classOf a := by
  apply Subtype.ext
  apply Quotient.sound
  exact Eventually.of_forall fun _ _ _ => rfl

theorem Coherent.class_sum (coh : Coherent V P) (hs : V ⊆ S) (i : S ⊆ T)
    (f : D.atLevel U.K S) (g : D.atLevel U.K T) (eq : f.val = g.val) :
    Finsupp.mapDomain classOf (P S f) = Finsupp.mapDomain classOf (P T g) := by
  rw [← coh S T hs i f g eq, ← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_congr fun a _ => (classOf_restrict i a).symm

private theorem class_sum_eq (coh : Coherent V P) (mono : Monotone (D.atLevel U.K))
    (hs : V ⊆ S) (ht : V ⊆ T) (f : D.atLevel U.K S) (g : D.atLevel U.K T)
    (eq : f.val = g.val) :
    Finsupp.mapDomain classOf (P S f) = Finsupp.mapDomain classOf (P T g) := by
  let x : D.atLevel U.K (S ∪ T) := ⟨f.val, mono Finset.subset_union_left f.property⟩
  exact (coh.class_sum hs Finset.subset_union_left f x rfl).trans
    (coh.class_sum ht Finset.subset_union_right g x eq.symm).symm

private theorem exists_class_parts (coh : Coherent V P) (mono : Monotone (D.atLevel U.K))
    (cover : ∀ f : D.space, ∃ S, V ⊆ S ∧ f.val ∈ D.atLevel U.K S) :
    ∃ A : U.ClassParts D, ∀ S, V ⊆ S → ∀ f : D.atLevel U.K S,
      Finsupp.mapDomain classOf (P S f) = A (includeLevel f) := by
  choose σ adm mem using cover
  let A := fun f : D.space => Finsupp.mapDomain classOf (P (σ f) ⟨f.val, mem f⟩)
  have group (f : D.space) (S) (hs : V ⊆ S) (hf : f.val ∈ D.atLevel U.K S) :
      A f = Finsupp.mapDomain classOf (P S ⟨f.val, hf⟩) :=
    class_sum_eq coh mono (adm f) hs _ _ rfl
  have add (f g : D.space) : A (f + g) = A f + A g := by
    let S := σ f ∪ σ g
    have hs : V ⊆ S := (adm f).trans Finset.subset_union_left
    have hf : f.val ∈ D.atLevel U.K S := mono Finset.subset_union_left (mem f)
    have hg : g.val ∈ D.atLevel U.K S := mono Finset.subset_union_right (mem g)
    rw [group (f + g) S hs ((D.atLevel U.K S).add_mem hf hg), group f S hs hf, group g S hs hg]
    exact map_add ((Finsupp.lmapDomain ℂ ℂ classOf).comp (P S)) ⟨f.val, hf⟩ ⟨g.val, hg⟩
  have smul (z : ℂ) (f : D.space) : A (z • f) = z • A f := by
    rw [group (z • f) (σ f) (adm f) ((D.atLevel U.K (σ f)).smul_mem z (mem f))]
    exact map_smul ((Finsupp.lmapDomain ℂ ℂ classOf).comp (P (σ f))) z ⟨f.val, mem f⟩
  refine ⟨{ toFun := A, map_add' := add, map_smul' := smul }, fun S hs f => ?_⟩
  exact (group (includeLevel f) S hs f.property).symm

end Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Stabilization.Global
open HeckeSpectrum

theorem heckeDescent : HeckeDescentStatement := by
  intro levels F _ _ G _ U D compat V I P e
  obtain ⟨mono, common, _⟩ := levels D U.K compat
  have cover (f : D.space) : ∃ S, V ⊆ S ∧ f.val ∈ D.atLevel U.K S := by
    obtain ⟨b, hb⟩ := f.property.2.2.2
    obtain ⟨S, hs, bound⟩ := common b V
    exact ⟨S, hs, (bound S (Finset.Subset.refl S)).2 _ f.property hb⟩
  refine ⟨e.coherent, fun _ _ d _ => e.unique_level d, ?_, ?_⟩
  · obtain ⟨A, group⟩ := exists_class_parts e.coherent mono cover
    refine ⟨A, ⟨?_, ?_, group⟩, ?_⟩
    · intro f
      obtain ⟨S, hs, hf⟩ := cover f
      let g : D.atLevel U.K S := ⟨f.val, hf⟩
      change (A (includeLevel g)).sum (fun _ z => z) = I (includeLevel g)
      rw [← group S hs g, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      exact e.total S hs g
    · intro b
      obtain ⟨S, hs, bound⟩ := common b V
      obtain ⟨C, hc⟩ := e.bound S hs b
      refine ⟨C.image classOf, fun f hf => ?_⟩
      let g : D.atLevel U.K S :=
        ⟨f.val, (bound S (Finset.Subset.refl S)).2 _ f.property hf⟩
      change (A (includeLevel g)).support ⊆ _
      rw [← group S hs g]
      exact Finsupp.mapDomain_support.trans (Finset.image_mono classOf (hc g hf))
    · intro B hB
      apply LinearMap.ext
      intro f
      obtain ⟨S, hs, hf⟩ := cover f
      let g : D.atLevel U.K S := ⟨f.val, hf⟩
      exact (hB.group S hs g).symm.trans (group S hs g)
  · intro A hA M aut f c hc
    obtain ⟨S, hs, hf⟩ := cover f
    let g : D.atLevel U.K S := ⟨f.val, hf⟩
    change c ∈ (A (includeLevel g)).support at hc
    rw [← hA.group S hs g] at hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
    exact ⟨S, a.val, aut S hs g a ha, rfl⟩

end Langlands.Stabilization.Global
