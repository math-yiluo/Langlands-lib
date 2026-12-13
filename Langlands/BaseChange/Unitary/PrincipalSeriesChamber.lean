import Langlands.BaseChange.Unitary.PrincipalSeriesInducingWeight
import Langlands.BaseChange.Unitary.PrincipalSeriesInflation
import Langlands.BaseChange.Unitary.PrincipalSeriesFixedLine
import Langlands.BaseChange.Unitary.SimilitudeRootSigns
import Langlands.BaseChange.Unitary.UnramifiedRadialFactors
import Langlands.Representation.Category.FiniteIndexRestriction

/-! # Antidominant embeddings of spherical irreducibles -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

open _root_.CategoryTheory MeasureTheory

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [IsTopologicalGroup G] {B : BorelData G} {V : SmoothRep.{0,u,u} ℂ G}
  {χ ψ : B.UnramifiedCharacter} {T : TorusCoordinates B} {R : RootData T}

/-- The representation occurs in some antidominant principal series. -/
def HasAntidominantEmbedding {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
    (V : SmoothRep.{0,u,u} ℂ G) : Prop :=
  ∃ χ : B.UnramifiedCharacter, R.IsAntidominant χ ∧ V.IsSubrepresentation (B.principalSeries χ)

/-- A nonzero integral transform on the orbit of a cyclic vector gives an embedding.
Only the formula for the given vector and its right translates is needed. -/
theorem isSubrepresentation_of_orbit_integral (hirr : V.IsIrreducible)
    (i : V ⟶ B.principalSeries χ) (v : V) (hv : v ≠ 0)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (r : X → G)
    (f : B.principalSeries ψ) (hf : f ≠ 0)
    (hint : ∀ g, Integrable (fun x => B.eval χ (SmoothRep.hom i v) (r x * g)) μ ∧
      (∫ x, B.eval χ (SmoothRep.hom i v) (r x * g) ∂μ) = B.eval ψ f g) :
    V.IsSubrepresentation (B.principalSeries ψ) := by
  let F (w : V) (g : G) (x : X) := B.eval χ (SmoothRep.hom i w) (r x * g)
  have hmul (a : G) (w : V) (g : G) : F (V.representation a w) g = F w (g * a) := by
    funext x
    unfold F
    rw [(SmoothRep.hom i).isIntertwining, ← mul_assoc]
    rfl
  have hadd (w y : V) (g : G) : F (w + y) g = F w g + F y g := by
    unfold F
    rw [map_add]
    rfl
  have hsmul (c : ℂ) (w : V) (g : G) : F (c • w) g = c • F w g := by
    unfold F
    rw [map_smul]
    rfl
  have hex (w : V) : ∃ t : B.principalSeries ψ, ∀ g, Integrable (F w g) μ ∧
      (∫ x, F w g x ∂μ) = B.eval ψ t g := by
    have hw : w ∈ Submodule.span ℂ (Set.range fun g => V.representation g v) := by
      rw [FiniteIndexRestriction.span_orbit_eq_top _ hirr hv]
      exact Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, rfl⟩ := hw
      refine ⟨(B.principalSeries ψ).representation a f, fun g => ?_⟩
      rw [hmul]
      exact hint (g * a)
    | zero =>
      refine ⟨0, fun g => ?_⟩
      have hz : F 0 g = 0 := by unfold F; rw [map_zero]; rfl
      simp only [hz, Pi.zero_apply, integral_zero]
      exact ⟨integrable_zero _ _ _, rfl⟩
    | add w y _ _ hw hy =>
      obtain ⟨s, hs⟩ := hw
      obtain ⟨t, ht⟩ := hy
      refine ⟨s + t, fun g => ?_⟩
      rw [hadd]
      refine ⟨(hs g).1.add (ht g).1, ?_⟩
      rw [integral_add' (hs g).1 (ht g).1, (hs g).2, (ht g).2]
      rfl
    | smul c w _ hw =>
      obtain ⟨s, hs⟩ := hw
      refine ⟨c • s, fun g => ?_⟩
      rw [hsmul]
      refine ⟨(hs g).1.smul c, ?_⟩
      simp only [Pi.smul_apply, integral_smul, (hs g).2]
      rfl
  choose j hj using hex
  let L : V →ₗ[ℂ] B.principalSeries ψ :=
    { toFun := j
      map_add' := fun w y => B.principalSeries_ext fun g => by
        rw [← (hj _ g).2, hadd, integral_add' (hj w g).1 (hj y g).1, (hj w g).2, (hj y g).2]
        rfl
      map_smul' := fun c w => B.principalSeries_ext fun g => by
        simp only [← (hj (c • w) g).2, hsmul, Pi.smul_apply, integral_smul, (hj w g).2]
        rfl }
  let J : V.representation.IntertwiningMap (B.principalSeries ψ).representation :=
    ⟨L, fun a => LinearMap.ext fun w => B.principalSeries_ext fun g => by
      change B.eval ψ (j (V.representation a w)) g = B.eval ψ (j w) (g * a)
      rw [← (hj _ g).2, hmul, (hj _ _).2]⟩
  have hJ : J v = f := B.principalSeries_ext fun g => ((hj v g).2.symm.trans (hint g).2)
  let : V.representation.IsIrreducible := hirr
  refine ⟨SmoothRep.ofHom J, (Representation.IsIrreducible.injective_or_eq_zero J).resolve_right ?_⟩
  intro hz
  exact hf (hJ.symm.trans (DFunLike.congr_fun hz v))

/-- Transport a spherical embedding through a Weyl representative in the convergence cone. -/
theorem isSubrepresentation_translate (hirr : V.IsIrreducible)
    (hv : Nontrivial (fixedVectors V.representation B.level.subgroup))
    (hdim : Module.finrank ℂ (fixedVectors (B.principalSeries χ).representation B.level.subgroup) = 1)
    (hi : V.IsSubrepresentation (B.principalSeries χ)) (hc : B.SphericalCFunctionStatement R)
    (n : B.WeylRepresentative) (hn : R.InConvergenceCone χ n.classOf) :
    V.IsSubrepresentation (B.principalSeries (n.translate χ)) := by
  obtain ⟨i, hi⟩ := hi
  obtain ⟨v, hv⟩ := exists_ne (0 : fixedVectors V.representation B.level.subgroup)
  obtain ⟨f, f', hf, hf', hint⟩ := hc.2 χ n hn
  let w := fixedVectorsMap (SmoothRep.hom i) B.level.subgroup v
  have hw : w.val ≠ 0 := fun h => hv (Subtype.ext (hi (h.trans (map_zero (SmoothRep.hom i)).symm)))
  obtain ⟨a, ha⟩ := fixed_eq_smul B.level.openSubgroup hdim w.property hw ⟨f, hf.1⟩
  have he : SmoothRep.hom i (a • v.val) = f := by rw [map_smul]; exact ha
  have hv' : a • v.val ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact zero_ne_one (α := ℂ) (he.symm ▸ hf.2 : B.eval χ 0 1 = 1)
  have hf'ne : f' ≠ 0 := by
    intro h
    have he' := hf'.2
    rw [h] at he'
    exact zero_ne_one (α := ℂ) he'
  let U := B.intertwiningRadical n
  let : MeasurableSpace U := _root_.borel U
  let : BorelSpace U := ⟨rfl⟩
  let : LocallyCompactSpace U := (B.isClosed_intertwiningRadical n).locallyCompactSpace
  let du := compactOpenHaar (restrictLevel B.level U (B.isClosed_intertwiningRadical n))
  refine isSubrepresentation_of_orbit_integral hirr i _ hv' du (fun x => (n.element : G)⁻¹ * x)
    (R.c χ n.classOf • f') (smul_ne_zero (R.c_ne_zero_inCone hn) hf'ne) ?_
  rw [he]
  exact hint

omit [LocallyCompactSpace G] [IsTopologicalGroup G] in
/-- Reflection of the absolute parameter of a translated character. -/
theorem mu_translate_reflection (χ : B.UnramifiedCharacter) (n : B.WeylRepresentative)
    (i : Fin R.count) (hn : n.classOf = R.reflection i) (τ : T.Lattice) :
    T.mu (n.translate χ) τ = T.mu χ τ - R.root i τ * T.mu χ (R.coroot i) := by
  let τ' := (R.action (R.reflection i)⁻¹ (Multiplicative.ofAdd τ)).toAdd
  have he : T.mu (n.translate χ) τ = T.mu χ τ' := by
    change Real.log ‖(χ.toMonoidHom (Langlands.Group.RelativeWeyl.torusAction B.borel.M
      n.classOf⁻¹ (T.atUniformizer τ)) : ℂ)‖ / Real.log (T.q : ℝ) = _
    rw [← T.mu_toAdd_valuation, R.valuation_equivariant, hn,
      TorusCoordinates.atUniformizer, T.valuation_uniformizer]
  have he' : (R.action (R.reflection i) (Multiplicative.ofAdd τ')).toAdd = τ := by
    unfold τ'
    rw [ofAdd_toAdd, map_inv, MulAut.apply_inv_self]
    rfl
  have hμ := R.mu_reflection χ i τ'
  have hr := R.root_reflection i τ'
  rw [he'] at hμ hr
  rw [he, hr, hμ, Int.cast_neg]
  ring

/-- Maximizing the absolute parameter on a strictly positive cocharacter reaches the
antidominant chamber. Every negative simple pairing would allow a further reflection. -/
theorem hasAntidominantEmbedding_of_labels (hirr : V.IsIrreducible)
    (hv : Nontrivial (fixedVectors V.representation B.level.subgroup))
    (hi : V.IsSubrepresentation (B.principalSeries χ))
    {S : Finset B.W} (hw : B.HasWeylWeights χ V S)
    (hcomm : ∀ a b : B.borel.M, a * b = b * a)
    (hdim : ∀ ψ, Module.finrank ℂ (fixedVectors (B.principalSeries ψ).representation
      B.level.subgroup) = 1)
    (hc : B.SphericalCFunctionStatement R)
    (href : ∀ i ∈ R.simple, R.inversions (R.reflection i) = {i})
    {τ : T.Lattice} (hτ : R.IsRegularPositive τ) : HasAntidominantEmbedding R V := by
  classical
  let A := {η : B.UnramifiedCharacter | V.IsSubrepresentation (B.principalSeries η)}
  have hfin : A.Finite := by
    refine Set.Finite.of_injOn (f := UnramifiedCharacter.toMonoidHom) ?_ ?_
      (S.finite_toSet.image χ.weylCharacter)
    · intro η hη
      exact (isSubrepresentation_iff_exists_label hirr hw hcomm η).mp hη
    · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h
      congr 1
  obtain ⟨η, hη, hmax⟩ := hfin.toFinset.exists_max_image (fun η => T.mu η τ)
    ⟨χ, hfin.mem_toFinset.mpr hi⟩
  have hsub := hfin.mem_toFinset.mp hη
  refine ⟨η, ?_, hsub⟩
  intro i hi'
  by_contra! hneg
  obtain ⟨n, hn⟩ := hc.1 (R.reflection i)
  have hcone : R.InConvergenceCone η n.classOf := by
    intro j hj
    rw [hn, href i hi', Finset.mem_singleton] at hj
    subst j
    rw [RootData.z, T.norm_atUniformizer]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast T.one_lt_q) hneg
  have ht := isSubrepresentation_translate hirr hv (hdim η) hsub hc n hcone
  have hm := hmax (n.translate η) (hfin.mem_toFinset.mpr ht)
  rw [mu_translate_reflection η n i hn] at hm
  have hlt : (R.root i τ : ℝ) * T.mu η (R.coroot i) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast hτ i) hneg
  linarith

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData
