import Langlands.AlgebraicGeometry.IndSchemeSheaf
import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic

/-! # Fpqc descent by passage to a common stage -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands

namespace AffineFpqc

private theorem effective {X : Scheme.{u}} {ι : Type u} [Finite ι] {Y : ι → Scheme.{u}}
    (f : ∀ i, Y i ⟶ X) (hf : Presieve.ofArrows Y f ∈ Scheme.precoverage @Flat X)
    [IsAffine X] [∀ i, IsAffine (Y i)] : EffectiveEpiFamily Y f := by
  let 𝒰 : X.Cover.{u} (Scheme.precoverage @Flat) := ⟨⟨ι, Y, f⟩, hf⟩
  have : Finite 𝒰.I₀ := ‹Finite ι›
  have : ∀ i, QuasiCompact (𝒰.f i) := fun i => inferInstanceAs (QuasiCompact (f i))
  have : Scheme.JointlySurjective (Scheme.precoverage @Flat.{u}) :=
    (fun P : MorphismProperty Scheme.{u} =>
      (inferInstance : Scheme.JointlySurjective (Scheme.precoverage P))) @Flat
  have : QuasiCompactCover 𝒰.1 := .of_finite
  rw [← Sieve.effectiveEpimorphic_family,
    Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro T
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (J := Scheme.fpqcTopology) (yoneda.obj T)).isSheafFor _ 𝒰.mem_propQCTopology

variable {k : CommRingCat.{u}} {X : (CommAlgCat.{u} k)ᵒᵖ}
  {ι : Type u} {Y : ι → (CommAlgCat.{u} k)ᵒᵖ} (f : ∀ i, Y i ⟶ X)
  [EffectiveEpiFamily (fun i => (spec k).obj (Y i)) (fun i => (spec k).map (f i))]

private theorem glue {T : Over (Spec k)} (s : ∀ i, (algSpec k).obj (Y i) ⟶ T)
    (hs : ∀ i j (W : (CommAlgCat.{u} k)ᵒᵖ) (a : W ⟶ Y i) (b : W ⟶ Y j),
      a ≫ f i = b ≫ f j → (algSpec k).map a ≫ s i = (algSpec k).map b ≫ s j) :
    ∃ t : (algSpec k).obj X ⟶ T, ∀ i, (algSpec k).map (f i) ≫ t = s i := by
  let p := fun i => (spec k).map (f i)
  let e := fun i => (s i).left
  have he : ∀ {Z : Scheme.{u}} (i j : ι) (g : Z ⟶ (spec k).obj (Y i))
      (h : Z ⟶ (spec k).obj (Y j)), g ≫ p i = h ≫ p j → g ≫ e i = h ≫ e j := by
    intro Z i j g h hgh
    obtain ⟨W, a, b, hab⟩ := exists_pullback (f i) (f j)
    have w : a ≫ f i = b ≫ f j := (spec k).map_injective (by
      rw [Functor.map_comp, Functor.map_comp, hab.w])
    have w' : (spec k).map a ≫ e i = (spec k).map b ≫ e j :=
      congrArg (fun t => t.left) (hs i j W a b w)
    have l := congrArg (hab.lift g h hgh ≫ ·) w'
    rwa [← Category.assoc, ← Category.assoc, hab.lift_fst, hab.lift_snd] at l
  let t := EffectiveEpiFamily.desc _ p e he
  have ht (i : ι) : p i ≫ t = e i := EffectiveEpiFamily.fac _ p e he i
  have hw : t ≫ T.hom = ((algSpec k).obj X).hom := by
    apply EffectiveEpiFamily.hom_ext _ p
    intro i
    rw [← Category.assoc, ht]
    exact (Over.w (s i)).trans (Over.w ((algSpec k).map (f i))).symm
  exact ⟨Over.homMk t hw, fun i => Over.OverMorphism.ext (ht i)⟩

end AffineFpqc

namespace IndSchemePresentation

variable {k : CommRingCat.{u}} {F : CommAlgCat.{u} k ⥤ Type v} (P : IndSchemePresentation F)

private theorem promote {n m : ℕ} (h : n ≤ m) {A : CommAlgCat.{u} k} {x : F.obj A}
    (hx : x ∈ Set.range (P.points n A)) : x ∈ Set.range (P.points m A) := by
  induction h with
  | refl => exact hx
  | @step m _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s ≫ P.step m, (P.compatible m A s).trans hs⟩

private theorem uniform {ι : Type u} [Finite ι] (A : ι → CommAlgCat.{u} k)
    (x : ∀ i, F.obj (A i)) :
    ∃ n, ∀ i, x i ∈ Set.range (P.points n (A i)) := by
  choose n hn using fun i => P.exhaustive (A i) (x i)
  obtain ⟨m, hm⟩ := (Set.finite_range n).bddAbove
  exact ⟨m, fun i => P.promote (hm (Set.mem_range_self i)) (hn i)⟩

open AffineFpqc

include P in
private theorem separated {X : (CommAlgCat.{u} k)ᵒᵖ}
    {ι : Type u} {Y : ι → (CommAlgCat.{u} k)ᵒᵖ} (f : ∀ i, Y i ⟶ X)
    [EffectiveEpiFamily (fun i => (spec k).obj (Y i)) (fun i => (spec k).map (f i))]
    (x y : F.obj X.unop) (h : ∀ i, F.map (f i).unop x = F.map (f i).unop y) : x = y := by
  obtain ⟨n, hn⟩ := P.exhaustive _ x
  obtain ⟨m, hm⟩ := P.exhaustive _ y
  obtain ⟨s, rfl⟩ := P.promote (le_max_left n m) hn
  obtain ⟨t, rfl⟩ := P.promote (le_max_right n m) hm
  apply congrArg (P.points _ _)
  apply Over.OverMorphism.ext
  apply EffectiveEpiFamily.hom_ext _ (fun i => (spec k).map (f i))
  intro i
  specialize h i
  rw [P.natural, P.natural] at h
  exact congrArg (fun a => a.left) (P.injective _ _ h)

end IndSchemePresentation

open AffineFpqc

/-- Descent for sequential ind-schemes over affine tests. -/
theorem indSchemeSheaf : IndSchemeSheafStatement.{u,v} := by
  intro k F P
  apply (Presieve.isSheaf_coverage (coverage k) (presheaf F)).mpr
  rintro X R ⟨ι, hι, Y, f, rfl, hf⟩
  have : IsAffine ((spec k).obj X) := affine X
  have : ∀ i, IsAffine ((spec k).obj (Y i)) := fun i => affine (Y i)
  have : EffectiveEpiFamily (fun i => (spec k).obj (Y i)) (fun i => (spec k).map (f i)) :=
    effective _ hf
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  obtain ⟨n, hn⟩ := P.uniform (fun i => (Y i).unop) x
  choose s hs using hn
  have hcomp : ∀ i j (W : (CommAlgCat.{u} k)ᵒᵖ) (a : W ⟶ Y i) (b : W ⟶ Y j),
      a ≫ f i = b ≫ f j → (algSpec k).map a ≫ s i = (algSpec k).map b ≫ s j := by
    intro i j W a b w
    apply P.injective n W.unop
    have h : F.map a.unop (x i) = F.map b.unop (x j) := hx i j W a b w
    rw [← hs i, ← hs j, P.natural, P.natural] at h
    exact h
  obtain ⟨t, ht⟩ := glue f s hcomp
  have hres (i : ι) : F.map (f i).unop (P.points n X.unop t) = x i := by
    rw [P.natural]
    exact (congrArg (P.points n (Y i).unop) (ht i)).trans (hs i)
  exact ⟨P.points n X.unop t, hres,
    fun y hy => P.separated f y _ (fun i => (hy i).trans (hres i).symm)⟩

end Langlands
