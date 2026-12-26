import Langlands.Stabilization.Local.WeightedReal.RealOrbitalPairing
import Langlands.Stabilization.Local.WeightedReal.OrbitalPairingProof
import Langlands.Stabilization.Local.WeightedReal.OrbitalDetectionProof
import Langlands.Stabilization.Local.WeightedReal.OrbitalCancellationProof
import Langlands.GroupScheme.Rational.SplitComponentLeviPoints

/-! # Proof of the pairing of real weighted orbital integrals

`realOrbitalPairing` proves `RealOrbitalPairingStatement` from the general
pairing `orbitalPairing`, applied to the twisted space `M̃(ℝ)` with the
linear forms `realJForm` on `C_c^∞(G(ℝ)) ⊗ Mes(G(ℝ))`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis
open Langlands.AlgebraicGeometry.PointTopology Langlands.HarmonicAnalysis
open SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ}

attribute [local instance] realPointsLocallyCompact

/-- Real points of an affine group scheme over `ℝ` form a Hausdorff space. -/
local instance realPointsT2 (H : GroupScheme (Spec (CommRingCat.of ℝ)))
    [IsAffine H.X.left] : T2Space (rationalPoints H) :=
  rationalPoint_t2Space ℝ H

section Forms

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
  [LocallyOfFiniteType M.X.hom] [IsAffineHom G.X.hom]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} [MeasurableSpace E] [BorelSpace E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]

/-- The weighted integral at `p` with the Haar measure `dh` of the neutral
centralizer, as the linear form `f ⊗ x ↦ coord(x) · J(p, dg₀, dh, f)` on
`C_c^∞(G(ℝ)) ⊗ Mes(G(ℝ))`, where `dg₀` is the reference Haar measure
`Measure.haar` and `coord` its coordinate on the Haar line. -/
def realJForm (X : RealJData D R a) (w : rationalPoints G →* ℂˣ) (hL : ElementLaws V X w)
    (p : rationalPoints M) (dh : Measure (X.neutral p)) [dh.IsHaarMeasure] :
    ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) ⊗[ℂ]
      HaarLine.Mes (rationalPoints G) →ₗ[ℂ] ℂ :=
  (IsLinearMap.mk' _ (hL.1 p Measure.haar dh)) ∘ₗ
    (HaarLine.testCoord (rationalPoints G) (ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))
      Measure.haar).toLinearMap

theorem realJForm_apply (X : RealJData D R a) (w : rationalPoints G →* ℂˣ)
    (hL : ElementLaws V X w) (p : rationalPoints M) (dh : Measure (X.neutral p))
    [dh.IsHaarMeasure] (y : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) ⊗[ℂ]
      HaarLine.Mes (rationalPoints G)) :
    realJForm X w hL p dh y = weightedJ X w p Measure.haar dh
      (HaarLine.testCoord (rationalPoints G) (ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))
        Measure.haar y) := rfl

/-- The value of `realJForm` at `f ⊗ dg` is the weighted integral with `dg`. -/
theorem realJForm_tmul (X : RealJData D R a) (w : rationalPoints G →* ℂˣ)
    (hL : ElementLaws V X w) (p : rationalPoints M) (dh : Measure (X.neutral p))
    [dh.IsHaarMeasure] (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure]
    (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    realJForm X w hL p dh (f ⊗ₜ HaarLine.vec _ dg) = weightedJ X w p dg dh f := by
  rw [realJForm_apply, HaarLine.testCoord_tmul, HaarLine.coord_vec,
    (hL.1 p Measure.haar dh).map_smul, hL.2.1 p Measure.haar dg dh dh f,
    Measure.haarScalarFactor_self, smul_eq_mul]
  simp

/-- Change of the Haar measure of the neutral centralizer. -/
theorem realJForm_haar (X : RealJData D R a) (w : rationalPoints G →* ℂˣ)
    (hL : ElementLaws V X w) (p : rationalPoints M) (dh dh' : Measure (X.neutral p))
    [dh.IsHaarMeasure] [dh'.IsHaarMeasure] :
    realJForm X w hL p dh' = ((Measure.haarScalarFactor dh' dh : ℂ))⁻¹ • realJForm X w hL p dh := by
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.smul_apply, realJForm_apply, realJForm_apply,
    hL.2.1 p Measure.haar Measure.haar dh dh', Measure.haarScalarFactor_self, smul_eq_mul]
  simp

/-- Change of representative in the twisted class. -/
theorem realJForm_conj (X : RealJData D R a) (w : rationalPoints G →* ℂˣ)
    (hL : ElementLaws V X w) (p y : rationalPoints M)
    (e : X.neutral p ≃ₜ* X.neutral ((rationalTwist τ).conj y p))
    (he : ∀ c : X.neutral p, (e c : rationalPoints M) = y⁻¹ * (c : rationalPoints M) * y)
    (dh : Measure (X.neutral p)) (dh' : Measure (X.neutral ((rationalTwist τ).conj y p)))
    [dh.IsHaarMeasure] [dh'.IsHaarMeasure] (hm : MeasurePreserving e dh dh') :
    realJForm X w hL ((rationalTwist τ).conj y p) dh' =
      (((leviCharacter D w y)⁻¹ : ℂˣ) : ℂ) • realJForm X w hL p dh := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.smul_apply, realJForm_apply, realJForm_apply,
    hL.2.2.1 p y e he Measure.haar dh dh' hm, smul_eq_mul]
  rfl

/-- Vanishing when `ω_M` is nontrivial on the full centralizer. -/
theorem realJForm_eq_zero (X : RealJData D R a) (w : rationalPoints G →* ℂˣ)
    (hL : ElementLaws V X w) (p : rationalPoints M) (dh : Measure (X.neutral p))
    [dh.IsHaarMeasure] (hω : ¬ (rationalTwist τ).centralizer p ≤ (leviCharacter D w).ker) :
    realJForm X w hL p dh = 0 := by
  refine LinearMap.ext fun x => ?_
  rw [realJForm_apply, hL.2.2.2 p Measure.haar dh hω, LinearMap.zero_apply]

end Forms

/-- The rational twisted space `M̃(ℝ)` is topological. -/
theorem realRationalTwist_isTopological [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    (τ : M ≅ M) : (rationalTwist τ).IsTopological :=
  TwistedSpace.ofAut_isTopological
    { toMulEquiv := rationalPoints.mapEquiv τ
      continuous_toFun := continuous_rationalPointMap ℝ τ.hom.hom.hom
      continuous_invFun := continuous_rationalPointMap ℝ τ.inv.hom.hom }

/-- The neutral centralizer is normal in the full centralizer when
conjugation carries neutral centralizers onto neutral centralizers. -/
theorem neutral_normal [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {R : Finset E} {a : Submodule ℝ E}
    (X : RealJData D R a)
    (hNe : ∀ (p y : rationalPoints M), ∃ e : X.neutral p ≃ₜ* X.neutral ((rationalTwist τ).conj y p),
      ∀ c : X.neutral p, (e c : rationalPoints M) = y⁻¹ * c * y)
    (p : rationalPoints M) :
    ((X.neutral p).subgroupOf ((rationalTwist τ).centralizer p)).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  obtain ⟨e, he⟩ := hNe p (g : rationalPoints M)⁻¹
  have hg : (rationalTwist τ).conj (g : rationalPoints M)⁻¹ p = p :=
    ((rationalTwist τ).centralizer p).inv_mem g.2
  have hmem := (e ⟨n, hn⟩).2
  rw [he, inv_inv, hg] at hmem
  simpa using hmem

set_option maxHeartbeats 1600000 in
/-- Detection of the real orbital integrals by tests supported near the point. -/
theorem realDetection [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [ChartedSpace W (rationalPoints M)]
    [IsManifold 𝓘(ℝ, W) ((⊤ : ℕ∞) : WithTop ℕ∞) (rationalPoints M)]
    (w : rationalPoints G →* ℂˣ) (hwc : Continuous (fun x => (w x : ℂ)))
    (t : OrbitalDatum X.neutral)
    (hlc : IsLocallyClosed {q | (rationalTwist τ).IsConjugate ⊤ t.point q})
    (hZ : (rationalTwist τ).centralizer t.point ≤ (leviCharacter D w).ker)
    (hint : ∀ f : ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M),
      Integrable (weightedOrbit (rationalTwist τ) t.point (X.neutral_le t.point)
        (leviCharacter D w) f) t.orbit.ν)
    (U : Set (rationalPoints M)) (hU : U ∈ 𝓝 t.point) :
    ∃ f : ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M),
      Function.support (f : rationalPoints M → ℂ) ⊆ U ∧
        orbital (rationalTwist τ) t.point (X.neutral_le t.point) t.orbit (leviCharacter D w) f ≠ 0 :=
  manifoldOrbitalDetection W (rationalTwist τ) t.point (X.neutral_le t.point) t.orbit
    (leviCharacter D w) (realRationalTwist_isTopological τ)
    (hwc.comp (continuous_rationalPoints_map (F := ℝ) D.j)) hlc hZ hint U hU

set_option maxHeartbeats 1600000 in
theorem realOrbitalPairing [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom G.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) [MeasurableSpace E]
    [BorelSpace E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V (rationalPoints G)] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [ChartedSpace W (rationalPoints M)]
    [IsManifold 𝓘(ℝ, W) ((⊤ : ℕ∞) : WithTop ℕ∞) (rationalPoints M)]
    (w : rationalPoints G →* ℂˣ)
    (hint : ∀ (t : OrbitalDatum X.neutral) (f : ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M)),
      Integrable (weightedOrbit (rationalTwist τ) t.point (X.neutral_le t.point)
        (leviCharacter D w) f) t.orbit.ν) :
    RealOrbitalPairingStatement (V := V) X w hint := by
  intro hwc hlc hNe hfin hL
  have hB := realRationalTwist_isTopological τ
  have hωc : Continuous (fun x : rationalPoints M => (leviCharacter D w x : ℂ)) :=
    hwc.comp (continuous_rationalPoints_map (F := ℝ) D.j)
  have hdet : ∀ t : OrbitalDatum X.neutral,
      (rationalTwist τ).centralizer t.point ≤ (leviCharacter D w).ker →
      ∀ U ∈ 𝓝 t.point, ∃ f : ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M),
        Function.support ((manifoldTestFunctions 𝓘(ℝ, W) (rationalPoints M)).subtype f) ⊆ U ∧
          orbitalForm (rationalTwist τ) X.neutral X.neutral_le (leviCharacter D w)
            (manifoldTestFunctions 𝓘(ℝ, W) (rationalPoints M)).subtype hint t f ≠ 0 := by
    intro t hZ U hU
    exact realDetection X w hwc t (hlc t.point) hZ (hint t) U hU
  have hO : ∀ t : OrbitalDatum X.neutral,
      ¬ (rationalTwist τ).centralizer t.point ≤ (leviCharacter D w).ker →
        orbitalForm (rationalTwist τ) X.neutral X.neutral_le (leviCharacter D w)
          (manifoldTestFunctions 𝓘(ℝ, W) (rationalPoints M)).subtype hint t = 0 := by
    intro t hω
    refine LinearMap.ext fun f => ?_
    exact orbitalCancellation (rationalTwist τ) t.point (X.neutral_le t.point) t.orbit
      (leviCharacter D w) (neutral_normal X hNe t.point) (hfin t.point) hω f
  obtain ⟨Φ, hΦ, huniq⟩ := orbitalPairing (rationalTwist τ) X.neutral X.neutral_le
    (leviCharacter D w) (manifoldTestFunctions 𝓘(ℝ, W) (rationalPoints M)).subtype hint
    (realJForm (V := V) X w hL) hB hlc hNe hdet hO
    (fun p dh dh' _ _ => realJForm_haar X w hL p dh dh')
    (fun p y e he dh dh' _ _ hm => realJForm_conj X w hL p y e he dh dh' hm)
    (fun p dh _ hω => realJForm_eq_zero X w hL p dh hω)
  refine ⟨Φ, fun t dg _ f => ?_, fun Ψ hΨ => huniq Ψ fun t => ?_⟩
  · rw [hΦ t, realJForm_tmul]
  · refine TensorProduct.ext' fun f x => ?_
    rw [← HaarLine.coord_smul_vec_self _ Measure.haar x, tmul_smul, map_smul, map_smul,
      hΨ t Measure.haar f, realJForm_tmul]

end Langlands.Stabilization.Local.WeightedReal
