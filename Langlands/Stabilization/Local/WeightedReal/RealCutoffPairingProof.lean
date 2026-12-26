import Langlands.Stabilization.Local.WeightedReal.RealCutoffPairing
import Langlands.Stabilization.Local.WeightedReal.RealOrbitalPairingProof
import Langlands.Stabilization.Local.WeightedReal.OrbitalCutoffProof

/-! # Proof of the real pairing on almost compact tests

`realCutoffPairing` proves `RealCutoffPairingStatement`: at each pair of Haar
coordinates the pairing of `realOrbitalPairing` is extended by
`orbitalCutoff`, and `haarLine_assemble` uses the one-dimensionality of the
Haar lines to assemble the extensions into one linear map. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct Filter
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis
open Langlands.AlgebraicGeometry.PointTopology Langlands.HarmonicAnalysis
open SimultaneousTransfer
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
attribute [local instance] realPointsLocallyCompact
attribute [local instance] realPointsT2

/-- The slice `δ ↦ (f ↦ P (δ ⊗ l) (f ⊗ m))` of a pairing of tensor products
at fixed second factors `l` and `m`. -/
def tensorSlice {D L T N : Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup L] [Module ℂ L]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup N] [Module ℂ N]
    (P : D ⊗[ℂ] L →ₗ[ℂ] (T ⊗[ℂ] N →ₗ[ℂ] ℂ)) (l : L) (m : N) : D →ₗ[ℂ] T →ₗ[ℂ] ℂ :=
  P.compl₁₂ ((TensorProduct.mk ℂ D L).flip l) ((TensorProduct.mk ℂ T N).flip m)

theorem tensorSlice_apply {D L T N : Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup L]
    [Module ℂ L] [AddCommGroup T] [Module ℂ T] [AddCommGroup N] [Module ℂ N]
    (P : D ⊗[ℂ] L →ₗ[ℂ] (T ⊗[ℂ] N →ₗ[ℂ] ℂ)) (l : L) (m : N) (d : D) (t : T) :
    tensorSlice P l m d t = P (d ⊗ₜ l) (t ⊗ₜ m) := rfl

/-- **Assembly over the Haar lines.** Let `Φ` pair `Δ ⊗ Mes(H₁)^*` with `T ⊗ Mes(H₂)`, let
`incl : T → A` be linear, and suppose that every slice `tensorSlice Φ l m` has exactly one
extension `L` to `A` that is continuous, restricts to the slice along `incl`, and satisfies the
cutoff law `L δ f = (slice δ) (cut f b)` whenever `P δ b`. Then there is exactly one pairing
`Ψ` of `Δ ⊗ Mes(H₁)^*` with `A ⊗ Mes(H₂)` that is continuous in the test, restricts to `Φ`
along `incl`, and is unchanged when `f` is replaced by `incl (cut f b)` whenever `P δ b`.
The pairing is built from the extension at the coordinates of Haar measures `μ₁` and `μ₂`. -/
theorem haarLine_assemble
    {H₁ H₂ : Type*} [Group H₁] [TopologicalSpace H₁] [IsTopologicalGroup H₁]
    [MeasurableSpace H₁] [BorelSpace H₁] [LocallyCompactSpace H₁] [Group H₂]
    [TopologicalSpace H₂] [IsTopologicalGroup H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [LocallyCompactSpace H₂] (μ₁ : Measure H₁) [μ₁.IsHaarMeasure] (μ₂ : Measure H₂)
    [μ₂.IsHaarMeasure] {Δ T A B : Type*} [AddCommGroup Δ] [Module ℂ Δ] [AddCommGroup T]
    [Module ℂ T] [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    (incl : T →ₗ[ℂ] A) (cut : A → B → T) (P : Δ → B → Prop)
    (Φ : Δ ⊗[ℂ] HaarLine.Dual H₁ →ₗ[ℂ] (T ⊗[ℂ] HaarLine.Mes H₂ →ₗ[ℂ] ℂ))
    (hcut : ∀ dl ms, ∃! L : Δ →ₗ[ℂ] A →ₗ[ℂ] ℂ, ∀ δ, Continuous (L δ) ∧
      (L δ).comp incl = tensorSlice Φ dl ms δ ∧
      ∀ b, P δ b → ∀ f, L δ f = tensorSlice Φ dl ms δ (cut f b)) :
    ∃! Ψ : Δ ⊗[ℂ] HaarLine.Dual H₁ →ₗ[ℂ] (A ⊗[ℂ] HaarLine.Mes H₂ →ₗ[ℂ] ℂ),
      (∀ δ dl ms, Continuous fun f => Ψ (δ ⊗ₜ dl) (f ⊗ₜ ms)) ∧
      (∀ δ dl g ms, Ψ (δ ⊗ₜ dl) (incl g ⊗ₜ ms) = Φ (δ ⊗ₜ dl) (g ⊗ₜ ms)) ∧
      ∀ δ dl ms b, P δ b → ∀ f,
        Ψ (δ ⊗ₜ dl) (f ⊗ₜ ms) = Ψ (δ ⊗ₜ dl) (incl (cut f b) ⊗ₜ ms) := by
  obtain ⟨L0, hL0, -⟩ := hcut (HaarLine.dualVec H₁ μ₁) (HaarLine.vec H₂ μ₂)
  let Ψ := L0.compl₁₂ (HaarLine.distCoord H₁ Δ μ₁).toLinearMap
    (HaarLine.testCoord H₂ A μ₂).toLinearMap
  have hΨ : ∀ δ dl f ms, Ψ (δ ⊗ₜ dl) (f ⊗ₜ ms) =
      dl (HaarLine.vec H₁ μ₁) * (HaarLine.coord H₂ μ₂ ms * L0 δ f) := by
    intro δ dl f ms
    simp only [Ψ, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, HaarLine.distCoord_tmul,
      HaarLine.testCoord_tmul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_left_comm _ _ _
  have hΦs : ∀ δ dl g ms, Φ (δ ⊗ₜ dl) (g ⊗ₜ ms) =
      dl (HaarLine.vec H₁ μ₁) * (HaarLine.coord H₂ μ₂ ms *
        Φ (δ ⊗ₜ HaarLine.dualVec H₁ μ₁) (g ⊗ₜ HaarLine.vec H₂ μ₂)) := by
    intro δ dl g ms
    obtain ⟨c, rfl⟩ := HaarLine.exists_smul_dualVec_eq H₁ μ₁ dl
    obtain ⟨c', rfl⟩ := HaarLine.exists_smul_vec_eq H₂ μ₂ ms
    simp only [tmul_smul, map_smul, LinearMap.smul_apply, HaarLine.dualVec_vec_self,
      HaarLine.coord_vec_self, smul_eq_mul, mul_one]
    exact mul_left_comm _ _ _
  have hΨΦ : ∀ δ dl g ms, Ψ (δ ⊗ₜ dl) (incl g ⊗ₜ ms) = Φ (δ ⊗ₜ dl) (g ⊗ₜ ms) := by
    intro δ dl g ms
    have e := LinearMap.congr_fun (hL0 δ).2.1 g
    rw [LinearMap.comp_apply, tensorSlice_apply] at e
    rw [hΨ, hΦs, e]
  have haΨ : ∀ δ dl ms, Continuous fun f => Ψ (δ ⊗ₜ dl) (f ⊗ₜ ms) := by
    intro δ dl ms
    have e : (fun f => Ψ (δ ⊗ₜ dl) (f ⊗ₜ ms)) = fun f =>
        dl (HaarLine.vec H₁ μ₁) * (HaarLine.coord H₂ μ₂ ms * L0 δ f) :=
      funext fun f => hΨ δ dl f ms
    rw [e]
    exact continuous_const.mul (continuous_const.mul (hL0 δ).1)
  have hcΨ : ∀ δ dl ms b, P δ b → ∀ f,
      Ψ (δ ⊗ₜ dl) (f ⊗ₜ ms) = Ψ (δ ⊗ₜ dl) (incl (cut f b) ⊗ₜ ms) := by
    intro δ dl ms b hb f
    have e1 := (hL0 δ).2.2 b hb f
    have e2 := LinearMap.congr_fun (hL0 δ).2.1 (cut f b)
    rw [LinearMap.comp_apply] at e2
    rw [hΨ, hΨ, e1, e2]
  -- the slices of any solution are the extensions of the slices of `Φ`
  have hsl : ∀ Ψ' : Δ ⊗[ℂ] HaarLine.Dual H₁ →ₗ[ℂ] (A ⊗[ℂ] HaarLine.Mes H₂ →ₗ[ℂ] ℂ),
      (∀ δ dl ms, Continuous fun f => Ψ' (δ ⊗ₜ dl) (f ⊗ₜ ms)) →
      (∀ δ dl g ms, Ψ' (δ ⊗ₜ dl) (incl g ⊗ₜ ms) = Φ (δ ⊗ₜ dl) (g ⊗ₜ ms)) →
      (∀ δ dl ms b, P δ b → ∀ f,
        Ψ' (δ ⊗ₜ dl) (f ⊗ₜ ms) = Ψ' (δ ⊗ₜ dl) (incl (cut f b) ⊗ₜ ms)) →
      ∀ dl ms δ, Continuous (tensorSlice Ψ' dl ms δ) ∧
        (tensorSlice Ψ' dl ms δ).comp incl = tensorSlice Φ dl ms δ ∧
        ∀ b, P δ b → ∀ f, tensorSlice Ψ' dl ms δ f = tensorSlice Φ dl ms δ (cut f b) := by
    intro Ψ' ha hcomp hc dl ms δ
    refine ⟨ha δ dl ms, LinearMap.ext fun g => hcomp δ dl g ms, fun b hb f => ?_⟩
    rw [tensorSlice_apply, tensorSlice_apply, hc δ dl ms b hb f, hcomp]
  refine ⟨Ψ, ⟨haΨ, hΨΦ, hcΨ⟩, fun Ψ' ⟨ha', hb', hc'⟩ => ?_⟩
  refine TensorProduct.ext' fun δ dl => TensorProduct.ext' fun f ms => ?_
  have e := (hcut dl ms).unique (hsl Ψ' ha' hb' hc' dl ms) (hsl Ψ haΨ hΨΦ hcΨ dl ms)
  exact LinearMap.congr_fun (LinearMap.congr_fun e δ) f

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ}

set_option maxHeartbeats 1600000 in
theorem realCutoffPairing [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom G.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) [MeasurableSpace E]
    [BorelSpace E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [IsManifold 𝓘(ℝ, V) ∞ (rationalPoints G)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [ChartedSpace W (rationalPoints M)]
    [IsManifold 𝓘(ℝ, W) ∞ (rationalPoints M)]
    (w : rationalPoints G →* ℂˣ)
    (hint : ∀ (t : OrbitalDatum X.neutral) (f : ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M)),
      Integrable (weightedOrbit (rationalTwist τ) t.point (X.neutral_le t.point)
        (leviCharacter D w) f) t.orbit.ν)
    {n : ℕ} (χ : Fin n → {c : rationalCharacters G // characterRestrict θ.hom c = c})
    (v : Fin n → ℝ) (hH : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin n → ℝ) ∞ (realHeight χ v)) :
    RealCutoffPairingStatement X w hint χ v hH := by
  classical
  let := testTopology V (rationalPoints G)
  let := almostCompactTopology V (Fin n → ℝ) (realHeight χ v)
  intro hwc hlc hNe hfin hL hMC hOH hPC hK
  let O := orbitalForm (rationalTwist τ) X.neutral X.neutral_le (leviCharacter D w)
    (manifoldTestFunctions 𝓘(ℝ, W) (rationalPoints M)).subtype hint
  let K : rationalPoints M → Fin n → ℝ := fun y => realHeight χ v (D.point y)
  obtain ⟨Φ, hΦ, huniqΦ⟩ := realOrbitalPairing (V := V) X w hint hwc hlc hNe hfin hL
  let incl := includeCompactTest V (Fin n → ℝ) hH
  -- the multiplier law of the orbital forms
  have h1 : ∀ (t : OrbitalDatum X.neutral) (b : ManifoldTestFunction 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ))
      (f : ManifoldTestFunction 𝓘(ℝ, W) (rationalPoints M)),
      O t (multiplyByCutoff W (Fin n → ℝ) hK b f) = b.val (K t.point) * O t f := by
    intro t b f
    exact (hOH.2.2 t.point b.val b.property.1.continuous).1 (X.neutral_le t.point) t.orbit.ν f.val
  -- the value of a slice of `Φ` at an orbital form
  have hJ : ∀ (t : OrbitalDatum X.neutral) (dl : HaarLine.Dual (rationalPoints M))
      (ms : HaarLine.Mes (rationalPoints G)), ∃ c : ℂ, ∀ f,
      tensorSlice Φ dl ms ⟨O t, mem_orbitalSpan O t⟩ f =
        c * weightedJ X w t.point Measure.haar t.orbit.dh f := by
    intro t dl ms
    obtain ⟨c, rfl⟩ := HaarLine.exists_smul_dualVec_eq _ t.dg dl
    obtain ⟨c', rfl⟩ := HaarLine.exists_smul_vec_eq _ (Measure.haar : Measure (rationalPoints G)) ms
    refine ⟨c * c', fun f => ?_⟩
    simp only [tensorSlice_apply, tmul_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [mul_comm c c', ← mul_assoc]
    exact congrArg (c' * c * ·) (hΦ t Measure.haar f)
  have hcont : ∀ (p : rationalPoints M) (dh : Measure (X.neutral p)) [dh.IsHaarMeasure],
      Continuous (weightedJ (V := V) X w p (Measure.haar : Measure (rationalPoints G)) dh) := by
    intro p dh _
    exact (hPC p Measure.haar dh (X.correction p).mwFamily (weightedJ X w p Measure.haar dh)
      (fun f => hMC p Measure.haar dh f)).1
  -- continuity and the multiplier law of the slices
  have h2 : ∀ (dl : HaarLine.Dual (rationalPoints M)) (ms : HaarLine.Mes (rationalPoints G))
      (t : OrbitalDatum X.neutral),
      Continuous (tensorSlice Φ dl ms ⟨O t, mem_orbitalSpan O t⟩) ∧
        ∀ (b : ManifoldTestFunction 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)) f,
          tensorSlice Φ dl ms ⟨O t, mem_orbitalSpan O t⟩
              (multiplyByCutoff V (Fin n → ℝ) hH b f) =
            b.val (K t.point) * tensorSlice Φ dl ms ⟨O t, mem_orbitalSpan O t⟩ f := by
    intro dl ms t
    obtain ⟨c, hc⟩ := hJ t dl ms
    have hfun : ⇑(tensorSlice Φ dl ms ⟨O t, mem_orbitalSpan O t⟩) =
        fun f => c * weightedJ X w t.point Measure.haar t.orbit.dh f := funext hc
    refine ⟨?_, fun b f => ?_⟩
    · rw [hfun]
      exact continuous_const.mul (hcont t.point t.orbit.dh)
    · rw [hc, hc, ((hOH.2.2 t.point b.val b.property.1.continuous).2 Measure.haar t.orbit.dh f
        (multiplyByCutoff V (Fin n → ℝ) hH b f) (fun x => rfl)).2.2.2
        (hMC t.point Measure.haar t.orbit.dh f).2]
      ring
  have hcut := fun (dl : HaarLine.Dual (rationalPoints M)) (ms : HaarLine.Mes (rationalPoints G)) =>
    orbitalCutoff W (rationalPoints M) V (rationalPoints G) (Fin n → ℝ) (Fin n → ℝ) K
      (realHeight χ v) hK hH (fun t : OrbitalDatum X.neutral => K t.point) O
      (tensorSlice Φ dl ms) h1 (h2 dl ms)
  -- the assembled pairing on almost compact tests
  obtain ⟨Ψ, ⟨haΨ, hΨΦ, hcΨ⟩, huniq⟩ :=
    haarLine_assemble (Measure.haar : Measure (rationalPoints M))
      (Measure.haar : Measure (rationalPoints G)) incl
      (fun f b => cutoffFamily V (Fin n → ℝ) (realHeight χ v) f b)
      (fun (δ : orbitalSpan O) (b : ManifoldTestFunction 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)) =>
        ∀ z ∈ K '' orbitalTestSupport δ.val, ∀ᶠ y in 𝓝 z, b.val y = 1)
      Φ (fun dl ms => (hcut dl ms).2)
  have hbΨ : ∀ (t : OrbitalDatum X.neutral) (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure]
      (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
      Ψ (⟨O t, mem_orbitalSpan O t⟩ ⊗ₜ HaarLine.dualVec _ t.dg) (incl f ⊗ₜ HaarLine.vec _ dg) =
        weightedJ X w t.point dg t.orbit.dh f := by
    intro t dg _ f
    rw [hΨΦ, hΦ t dg f]
  -- every solution has the slices characterized by the cutoff extension
  have hspec : ∀ Ψ' : orbitalSpan O ⊗[ℂ] HaarLine.Dual (rationalPoints M) →ₗ[ℂ]
        (almostCompact V (Fin n → ℝ) (realHeight χ v) ⊗[ℂ]
          HaarLine.Mes (rationalPoints G) →ₗ[ℂ] ℂ),
      (∀ (t : OrbitalDatum X.neutral) (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure]
        (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
        Ψ' (⟨O t, mem_orbitalSpan O t⟩ ⊗ₜ HaarLine.dualVec _ t.dg) (incl f ⊗ₜ HaarLine.vec _ dg) =
          weightedJ X w t.point dg t.orbit.dh f) →
      ∀ δ dl g ms, Ψ' (δ ⊗ₜ dl) (incl g ⊗ₜ ms) = Φ (δ ⊗ₜ dl) (g ⊗ₜ ms) := by
    intro Ψ' hb δ dl g ms
    have hΨ'' : Ψ'.compl₂ (TensorProduct.map incl LinearMap.id) = Φ :=
      huniqΦ _ fun t dg _ f => by
        rw [LinearMap.compl₂_apply, TensorProduct.map_tmul, LinearMap.id_apply]
        exact hb t dg f
    rw [← hΨ'', LinearMap.compl₂_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  exact ⟨(hcut 0 0).1, Ψ, ⟨haΨ, hbΨ, hcΨ⟩,
    fun Ψ' ⟨ha', hb', hc'⟩ => huniq Ψ' ⟨ha', hspec Ψ' hb', hc'⟩⟩

end Langlands.Stabilization.Local.WeightedReal
