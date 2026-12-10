import Langlands.Analysis.OperatorTraceIsometry
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.Tempered
import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.ParabolicLanglands
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-!
# Hilbert representations related by isometries

Traces, topological irreducibility and central characters pass along a linear isometric
equivalence that intertwines two representations, and admissibility passes to an isometric
subrepresentation. A trace on a subgroup `H` vanishes when some element `z` of `H` acts by a
scalar `b` and the test function is covariant under `z` by a scalar `a` with `a b ≠ 1`; the
witnessing element must lie in `H`. A topologically irreducible continuous representation of a separable
group lives on a separable Hilbert space. The group `⁰M` of a parabolic pair is its own zero
group, so that the inducing representations of basic data are unitary.
-/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped InnerProductSpace Matrix

set_option autoImplicit false

namespace Langlands.RealReductive

section Isometry

variable {G : Type*} [Group G] [TopologicalSpace G]
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {π : G →* (V →L[ℂ] V)} {π' : G →* (W →L[ℂ] W)}

/-- A trace passes along a linear isometric equivalence intertwining the actions. -/
theorem HasTraceOn.of_linearIsometryEquiv [CompleteSpace V] [CompleteSpace W]
    (e : V ≃ₗᵢ[ℂ] W) (he : ∀ (g : G) (x : V), e (π g x) = π' g (e x))
    {H : Subgroup G} [MeasurableSpace H] [BorelSpace H] {μ : Measure H} {f : G → ℂ} {c : ℂ}
    (h : HasTraceOn π H μ f c) : HasTraceOn π' H μ f c := by
  obtain ⟨T, hT, hc, hint⟩ := h
  refine ⟨isometryConj e T, isTraceClass_isometryConj e T hT,
    (operatorTrace_isometryConj e T hT).trans hc, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨hi, hx⟩ := hint x
  have hfun : (fun h : H => f (h : G) • π' (h : G) (e x)) =
      fun h : H => e (f (h : G) • π (h : G) x) := by
    funext h
    rw [map_smul, he]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact (e.integrable_comp_iff).mpr hi
  · rw [isometryConj_apply, hx, hfun]
    exact (e.toLinearIsometry.integral_comp_comm _).symm

/-- Traces agree for two representations intertwined by a linear isometric equivalence. -/
theorem hasTraceOn_iff_of_linearIsometryEquiv [CompleteSpace V] [CompleteSpace W]
    (e : V ≃ₗᵢ[ℂ] W) (he : ∀ (g : G) (x : V), e (π g x) = π' g (e x))
    {H : Subgroup G} [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ) (c : ℂ) :
    HasTraceOn π H μ f c ↔ HasTraceOn π' H μ f c := by
  refine ⟨HasTraceOn.of_linearIsometryEquiv e he, HasTraceOn.of_linearIsometryEquiv e.symm ?_⟩
  intro g y
  apply e.injective
  rw [he, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

omit [TopologicalSpace G] in
/-- Topological irreducibility passes along a linear isometric equivalence intertwining the
actions. -/
theorem IsTopologicallyIrreducible.of_linearIsometryEquiv (e : V ≃ₗᵢ[ℂ] W)
    (he : ∀ (g : G) (x : V), e (π g x) = π' g (e x)) (h : IsTopologicallyIrreducible π) :
    IsTopologicallyIrreducible π' := by
  obtain ⟨hnt, hirr⟩ := h
  refine ⟨e.toEquiv.nontrivial_congr.mp hnt, fun U hU hinv => ?_⟩
  let U' : Submodule ℂ V := U.comap e.toLinearEquiv.toLinearMap
  have hU' : IsClosed (U' : Set V) := hU.preimage e.continuous
  have hinv' : ∀ (g : G), ∀ w ∈ U', π g w ∈ U' := by
    intro g w hw
    change e (π g w) ∈ U
    rw [he]
    exact hinv g (e w) hw
  rcases hirr U' hU' hinv' with h | h
  · left
    refine eq_bot_iff.mpr fun y hy => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ∈ U' := hy
    rw [h, Submodule.mem_bot] at hx
    simp [hx]
  · right
    refine eq_top_iff.mpr fun y _ => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ∈ U' := by rw [h]; trivial
    exact hx

/-- Admissibility passes to a representation that embeds isometrically and equivariantly. -/
theorem isAdmissible_of_linearIsometry (e : V →ₗᵢ[ℂ] W)
    (he : ∀ (g : G) (x : V), e (π g x) = π' g (e x)) {K : Subgroup G}
    (h : Langlands.Archimedean.IsAdmissible π' K) : Langlands.Archimedean.IsAdmissible π K := by
  intro d τ hτ
  have := h d τ hτ
  let Φ : intertwiners π K d τ →ₗ[ℂ] intertwiners π' K d τ :=
    { toFun := fun T => ⟨e.toLinearMap.comp T.1, fun k x => by
        change e (T.1 (τ k *ᵥ x)) = π' (k : G) (e (T.1 x))
        rw [T.2 k x, he]⟩
      map_add' := fun S T => Subtype.ext (LinearMap.comp_add _ _ _)
      map_smul' := fun c T => Subtype.ext (LinearMap.comp_smul _ _ _) }
  have hΦ : Function.Injective Φ := by
    intro S T hST
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply e.injective
    exact LinearMap.congr_fun (congrArg Subtype.val hST) x
  exact Module.Finite.of_injective Φ hΦ

omit [TopologicalSpace G] in
/-- A scalar action passes back along an injective equivariant map. -/
theorem smul_of_injective_intertwining (e : V →ₗ[ℂ] W) (he_inj : Function.Injective e)
    (he : ∀ (g : G) (x : V), e (π g x) = π' g (e x)) {g : G} {c : ℂ}
    (h : ∀ y : W, π' g y = c • y) (x : V) : π g x = c • x := by
  apply he_inj
  rw [he, h, map_smul]

/-- **Traces vanish against a mismatched central scalar.** Let `z ∈ H` act by the scalar `b`
and let `f(z g) = a f(g)` on `H`. For a left-invariant measure on `H`, the integrated operator
`T` satisfies `T = a b T`, so `T = 0` and the trace is `0` when `a b ≠ 1`. -/
theorem HasTraceOn.eq_zero_of_covariant [CompleteSpace V] [IsTopologicalGroup G]
    {H : Subgroup G} [MeasurableSpace H] [BorelSpace H] {μ : Measure H}
    [hμ : μ.IsMulLeftInvariant]
    {f : G → ℂ} {c : ℂ} (h : HasTraceOn π H μ f c) (z : H) {a b : ℂ}
    (hf : ∀ g : H, f ((z : G) * (g : G)) = a * f g) (hπ : ∀ x : V, π z x = b • x)
    (hab : a * b ≠ 1) : c = 0 := by
  obtain ⟨T, -, hc, hint⟩ := h
  have hT : T = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨-, hx⟩ := hint x
    have h1 : T x = ∫ g : H, f ((z * g : H) : G) • π ((z * g : H) : G) x ∂μ := by
      rw [hx]
      exact (integral_mul_left_eq_self (fun g : H => f (g : G) • π (g : G) x) z).symm
    have h2 : (fun g : H => f ((z * g : H) : G) • π ((z * g : H) : G) x) =
        fun g : H => (a * b) • (f (g : G) • π (g : G) x) := by
      funext g
      rw [Subgroup.coe_mul, hf g, map_mul, mul_apply_eq_comp, hπ, smul_smul,
        smul_smul]
      congr 1
      ring
    rw [h2, integral_smul, ← hx] at h1
    have h3 : (1 - a * b) • T x = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    rw [zero_apply]
    exact (smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (Ne.symm hab))
  rw [← hc, hT, operatorTrace_zero]

omit [TopologicalSpace G] in
/-- The inverse of an intertwining linear isometric equivalence intertwines. -/
theorem symm_intertwining_of_linearIsometryEquiv (e : V ≃ₗᵢ[ℂ] W)
    (he : ∀ (g : G) (x : V), e (π g x) = π' g (e x)) (g : G) (y : W) :
    e.symm (π' g y) = π g (e.symm y) := by
  apply e.injective
  rw [he, e.apply_symm_apply, e.apply_symm_apply]

omit [TopologicalSpace G] in
/-- An intertwining linear map sends `K`-finite vectors to `K`-finite vectors: the span of the
`K`-orbit of `e x` is the image under `e` of the span of the `K`-orbit of `x`. -/
theorem mem_kFiniteVectors_of_intertwining (e : V →ₗ[ℂ] W)
    (he : ∀ (g : G) (x : V), e (π g x) = π' g (e x)) {K : Subgroup G} {x : V}
    (hx : x ∈ kFiniteVectors (linearRepresentation π) K) :
    e x ∈ kFiniteVectors (linearRepresentation π') K := by
  rw [mem_kFiniteVectors_iff] at hx ⊢
  have hspan : Submodule.span ℂ (Set.range fun k : K => linearRepresentation π' (k : G) (e x)) =
      (Submodule.span ℂ (Set.range fun k : K => linearRepresentation π (k : G) x)).map e := by
    have hfun : (fun k : K => linearRepresentation π' (k : G) (e x)) =
        e ∘ fun k : K => linearRepresentation π (k : G) x :=
      funext fun k => (he k x).symm
    rw [hfun, Set.range_comp, Submodule.map_span]
  rw [hspan]
  infer_instance

/-- On the zero space every test function has trace `0`. -/
theorem hasTraceOn_zero_of_subsingleton [CompleteSpace V] [Subsingleton V]
    (π : G →* (V →L[ℂ] V)) (H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) (f : G → ℂ) : HasTraceOn π H μ f 0 := by
  refine ⟨0, isTraceClass_zero, operatorTrace_zero, ?_⟩
  intro x
  have h0 : (fun h : H => f (h : G) • π (h : G) x) = 0 :=
    funext fun _ => Subsingleton.elim _ _
  exact ⟨h0 ▸ integrable_zero _ _ _, Subsingleton.elim _ _⟩

/-- **A central character of a continuous representation on a nonzero space is continuous**:
for `x ≠ 0` it is `z ↦ ⟪x, π(z) x⟫ / ⟪x, x⟫`. -/
theorem continuous_of_centralScalar [IsTopologicalGroup G] (hcont : IsContinuousRepresentation π)
    [Nontrivial V] {ω : Subgroup.center G →* ℂˣ}
    (hω : ∀ (z : Subgroup.center G) (x : V), π z x = (ω z : ℂ) • x) : Continuous ω := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hxx : ⟪x, x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hx
  have hval (z : Subgroup.center G) : (ω z : ℂ) = ⟪x, π z x⟫_ℂ / ⟪x, x⟫_ℂ := by
    rw [hω, inner_smul_right, mul_div_cancel_right₀ _ hxx]
  have hc : Continuous fun z : Subgroup.center G => (ω z : ℂ) := by
    simp_rw [hval]
    refine Continuous.div_const (continuous_const.inner ?_) _
    exact hcont.comp ((continuous_subtype_val).prodMk continuous_const)
  refine Units.continuous_iff.mpr ⟨hc, ?_⟩
  have : (fun z : Subgroup.center G => ((ω z)⁻¹ : ℂˣ).val) =
      fun z => (ω z⁻¹ : ℂ) := by
    funext z
    rw [map_inv]
  rw [this]
  exact hc.comp continuous_inv

end Isometry

section Separable

variable {G : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace.SeparableSpace G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **A topologically irreducible continuous representation of a separable group lives on a
separable space**: the closed span of an orbit of a nonzero vector is invariant, hence everything,
and the orbit is a continuous image of the group. -/
theorem separableSpace_of_isTopologicallyIrreducible {π : G →* (V →L[ℂ] V)}
    (hcont : IsContinuousRepresentation π) (hirr : IsTopologicallyIrreducible π) :
    TopologicalSpace.SeparableSpace V := by
  have : Nontrivial V := hirr.1
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  let S : Set V := Set.range fun g : G => π g x
  have hc : Continuous fun g : G => π g x := hcont.comp (continuous_id.prodMk continuous_const)
  have hS : TopologicalSpace.IsSeparable S := by
    have := (TopologicalSpace.isSeparable_univ_iff.mpr ‹TopologicalSpace.SeparableSpace G›).image hc
    simpa only [Set.image_univ] using this
  let U := (Submodule.span ℂ S).topologicalClosure
  have hxU : x ∈ U :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, by simp⟩)
  have hinv : ∀ (g : G), ∀ w ∈ U, π g w ∈ U := by
    intro g w hw
    have hspan : ((Submodule.span ℂ S : Set V)) ⊆ (π g) ⁻¹' (Submodule.span ℂ S : Set V) := by
      have hle : Submodule.span ℂ S ≤ (Submodule.span ℂ S).comap (π g).toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨h, rfl⟩
        exact Submodule.subset_span ⟨g * h, by simp⟩
      exact hle
    have hw' : w ∈ closure (Submodule.span ℂ S : Set V) := by
      rwa [← Submodule.topologicalClosure_coe]
    have := map_mem_closure (π g).continuous hw' hspan
    change π g w ∈ ((Submodule.span ℂ S).topologicalClosure : Set V)
    rwa [Submodule.topologicalClosure_coe]
  rcases hirr.2 U (Submodule.isClosed_topologicalClosure _) hinv with h | h
  · exact absurd ((Submodule.mem_bot ℂ).mp (h ▸ hxU)) hx
  · have hsep : TopologicalSpace.IsSeparable (U : Set V) := by
      rw [Submodule.topologicalClosure_coe]
      exact hS.span.closure
    rw [h, Submodule.top_coe] at hsep
    exact TopologicalSpace.isSeparable_univ_iff.mp hsep

end Separable

section HaarIndependence

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- **Temperedness does not depend on the Haar measure of `⁰G`**: two Haar measures on the
locally compact, second countable group `⁰G` differ by a positive finite scalar
(`MeasureTheory.Measure.isMulLeftInvariant_eq_smul`), and `L^p` membership is unchanged by such a
scalar. -/
theorem IsTempered.of_isHaarMeasure [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {π : HilbertRepresentation G} {μ μ' : Measure R.zeroGroup} [hμ : μ.IsHaarMeasure]
    [hμ' : μ'.IsHaarMeasure] (h : IsTempered R π μ) : IsTempered R π μ' := by
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  refine ⟨h.1, fun p hp v hv w hw => ?_⟩
  rw [Measure.isMulLeftInvariant_eq_smul μ' μ]
  exact (h.2 p hp v hv w hw).smul_measure_nnreal

/-- Temperedness for one Haar measure of `⁰G` is temperedness for every Haar measure. -/
theorem isTempered_iff_of_isHaarMeasure [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {π : HilbertRepresentation G} (μ μ' : Measure R.zeroGroup) [hμ : μ.IsHaarMeasure]
    [hμ' : μ'.IsHaarMeasure] : IsTempered R π μ ↔ IsTempered R π μ' :=
  ⟨IsTempered.of_isHaarMeasure, IsTempered.of_isHaarMeasure⟩

/-- **Temperedness passes along an intertwining linear isometric equivalence**: it preserves
the inner products, and its inverse matches the `K`-finite vectors and the coefficients. -/
theorem IsTempered.of_linearIsometryEquiv [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {π π' : HilbertRepresentation G} (e : π.Space ≃ₗᵢ[ℂ] π'.Space)
    (he : ∀ (g : G) (x : π.Space), e (π.action g x) = π'.action g (e x))
    {μ : Measure R.zeroGroup} (h : IsTempered R π μ) : IsTempered R π' μ := by
  have hs := symm_intertwining_of_linearIsometryEquiv e he
  refine ⟨fun g x y => ?_, fun p hp v hv w hw => ?_⟩
  · rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← he, ← he, e.inner_map_map,
      e.inner_map_map]
    exact h.1 g _ _
  · have hv' := mem_kFiniteVectors_of_intertwining e.symm.toLinearIsometry.toLinearMap hs hv
    have hw' := mem_kFiniteVectors_of_intertwining e.symm.toLinearIsometry.toLinearMap hs hw
    have hcoeff := h.2 p hp _ hv' _ hw'
    have hfun : (fun g : R.zeroGroup => ⟪v, π'.action (g : G) w⟫_ℂ) =
        fun g : R.zeroGroup => ⟪e.symm v, π.action (g : G) (e.symm w)⟫_ℂ := by
      funext g
      rw [← hs, e.symm.inner_map_map]
    rw [hfun]
    exact hcoeff

end HaarIndependence

section ZeroLevi

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

variable (P : ParabolicPair R)

/-- **`⁰M` is its own zero group**: a continuous real character of `M = P.zeroLeviSubgroup`
extends to `Z_G(A)` through the homomorphism `P.zeroLeviPart`, which is the identity on `M`,
so its square is trivial on `M` by the definition of `M`. -/
theorem zeroLevi_zeroGroup_eq_top : P.zeroLevi.zeroGroup = ⊤ := by
  refine eq_top_iff.mpr fun m _ => ?_
  intro χ hχ
  obtain ⟨hm, hm'⟩ := m.property
  have h := hm' (χ.comp P.zeroLeviPart) (hχ.comp P.continuous_zeroLeviPart)
  have hpart : P.zeroLeviPart ⟨m, hm⟩ = m := by
    apply Subtype.ext
    rw [coe_zeroLeviPart, P.splitCoord_of_mem (m := ⟨m, hm⟩) m.property, P.splitPartExp_zero,
      inv_one, mul_one]
  simpa only [MonoidHom.comp_apply, hpart] using h

variable {P}

/-- The inducing representation of basic data is topologically irreducible. -/
theorem IsBasicData.isIrreducible {δ : HilbertRepresentation P.zeroLeviSubgroup}
    {ν : P.ComplexDual} (h : P.IsBasicData δ ν) : δ.IsIrreducible := by
  rcases h.2 with h | h
  · exact h.1
  · exact h.1.1

/-- The inducing representation of basic data is unitary on `M`: for a discrete series this is
unitarity on the zero group of `M`, which is all of `M` (`zeroLevi_zeroGroup_eq_top`). -/
theorem IsBasicData.isUnitary {δ : HilbertRepresentation P.zeroLeviSubgroup}
    {ν : P.ComplexDual} (h : P.IsBasicData δ ν) : δ.IsUnitary := by
  rcases h.2 with h | h
  · obtain ⟨_, _, _, _, μ, _, hds⟩ := h
    intro g x y
    have hg : g ∈ P.zeroLevi.zeroGroup := by
      rw [P.zeroLevi_zeroGroup_eq_top]
      trivial
    exact hds.1 ⟨g, hg⟩ x y
  · exact h.2

end ParabolicPair

end ZeroLevi

end Langlands.RealReductive
