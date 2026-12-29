import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyPhase
import Langlands.Representation.RealReductive.CartanImaginaryCharacterTransfer
import Langlands.Representation.RealReductive.CartanWeylDiscriminant
import Langlands.Representation.RealReductive.RhoCoverCharacterDescent

/-! # Discriminant normalization of ordinary Cartan rows -/

noncomputable section
open Set Filter Topology Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Cayley.Source
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w q
variable {A : ArchOrbital.{u,v,w}} {𝔸 : Type} [Ring 𝔸] [Algebra ℝ 𝔸]
  [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (H →ₗ[ℝ] ℂ)} (T : Source R H P)

set_option maxHeartbeats 1200000

/-- Orbital integral on the group with the square root of the absolute Weyl discriminant. -/
def normalized (h : R.cartanSubgroup H) (f : R.zeroGroup → ℂ) : ℂ :=
  (Real.sqrt |R.weylDiscriminant ((h : R.zeroGroup) : G)| : ℂ) *
    cartanOrbitalIntegral H T.ν (h : R.zeroGroup) f

private theorem combine (z w d f : ℂ) (s m : ℝ) (hw : w ≠ 0) (hs : ‖z‖ = ‖w‖ * s) :
    z / (w * (s : ℂ)) * (w * d * ((m / ‖w * d‖ : ℝ) : ℂ) * f) =
      z * d / (‖z * d‖ : ℂ) * ((m : ℂ) * f) := by
  rw [norm_mul z, hs, norm_mul w, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (w⁻¹ * w) * (z * d * (↑‖d‖)⁻¹ * ((s : ℂ)⁻¹ * (↑‖w‖)⁻¹) * (m * f)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hw, one_mul]; ring

/-- On the regular set the imaginary phase accounts for the entire difference
between the two normalizations for adapted roots. -/
theorem invariant_eq_phase_mul {X : H}
    (ha : ∀ α ∈ P, ¬ R.IsImaginaryCartanRoot H α → 0 < (α X).re)
    {x : R.rhoCover H P} (hx : x ∈ R.rhoCoverRegularSet H P) (f : R.zeroGroup → ℂ) :
    R.invariantIntegral H P T.ν f x =
      partialDenominator x / (‖partialDenominator x‖ : ℂ) * T.normalized x.val.1 f := by
  let I := P.filter (R.IsImaginaryCartanRoot H)
  obtain ⟨y, hy⟩ := R.rhoCoverProjection_surjective H I x.val.1
  change y.val.1 = x.val.1 at hy
  have hr := isRegular_of_mem_rhoCoverRegularSet T.connected T.cartan T.pos
    (fun _ => R.finrank_cartanRootSpace_eq_one T.cartan) hx
  rw [← hy] at hr
  have hn := norm_rhoCoverSecond_eq_of_subset (Finset.filter_subset _ _) x y hy.symm
  have h := invariantIntegral_adapted_phase T.connected T.cartan T.pos rfl ha T.ν f x y hy.symm hr
  let d := ∏ α ∈ I, cartanDenominatorFactor x.val.1 α
  have hd : R.weylDenominator H I y = (y.val.2 : ℂ) * d := by
    simp only [weylDenominator, d, hy, cartanDenominatorFactor, Units.val_inv_eq_inv_val]
  dsimp only at h
  rw [h, hd, normalized, ← norm_weylDenominator_eq_sqrt_abs_discriminant T.cartan T.pos x]
  rw [hy] at hn ⊢
  exact combine _ _ d _ _ _ (Units.ne_zero _) hn

attribute [local instance] haar haarH right

/-- With the discriminant normalization only the quotient of Haar measure
scalars enters a change of Cartan data on the same subgroup. -/
theorem change_normalized {Q : Finset (H →ₗ[ℝ] ℂ)} (S : Source R H Q)
    (h : R.cartanSubgroup H) (f : R.zeroGroup → ℂ) :
    S.normalized h f = T.quotientRatio S * T.normalized h f := by
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have : LocallyCompactSpace (R.cartanSubgroup H) := (R.isClosed_cartanSubgroup H).locallyCompactSpace
  unfold normalized cartanOrbitalIntegral quotientRatio
  rw [Langlands.QuotientIntegration.IsCompatible.integral_haar_change
    (R.isClosed_cartanSubgroup H) T.compatible S.compatible, mul_left_comm]

/-- A single nonzero multiplier works for all tests on a sufficiently small
regular part of the sector, for any initial positive system and lift. -/
theorem exists_normalization (c : T.Cell) : ∃ a : ℂ, a ≠ 0 ∧
    ∀ᶠ z in 𝓝[T.directions c] 0, ∀ f : R.zeroGroup → ℂ,
      let x := T.x * R.rhoCoverExp T.connected T.cartan T.pos z
      T.normalized x.val.1 f = a * R.invariantIntegral H P T.ν f x := by
  obtain ⟨X, _, hX⟩ := exists_cartan_splitRegular T.cartan
  obtain ⟨Q, hQ, _, ha⟩ := exists_adapted_cartanPositiveSystem T.cartan T.pos X hX
  let S : Source R H Q := {
    connected := T.connected
    cartan := T.cartan
    pos := hQ
    x := rhoCoverTransferMap (daggerLie_mem_of_isThetaStableCartan T.cartan) T.pos hQ T.x
    d := T.d
    μ := T.μ
    h := T.h
    ν := T.ν
    compatible := T.compatible }
  obtain ⟨e, he, hsub⟩ := S.change_sector T rfl c.property
  obtain ⟨b, hb, hp⟩ := S.exists_phase ha ⟨e, he⟩
  have hb' : b ≠ 0 := by
    intro h
    simp [h] at hb
  refine ⟨(S.ratio T * b)⁻¹, inv_ne_zero (mul_ne_zero (S.ratio_ne T) hb'), ?_⟩
  have hs : T.directions c ⊆ S.imaginaryWalls.sector e := fun _ hz => hsub hz.1
  filter_upwards [T.directions_regular c, hp.filter_mono (nhdsWithin_mono 0 hs)] with z hz h f
  dsimp only at h ⊢
  rw [S.change_value T rfl, S.invariant_eq_phase_mul ha (S.change_regular T rfl z hz),
    h, ← mul_assoc (S.ratio T), inv_mul_cancel_left₀ (mul_ne_zero (S.ratio_ne T) hb')]
  rfl

/-- Quotient evaluations given by discriminant-normalized ordinary integrals
supply the comparison data for `Rows.chamber` and `Rows.charted`. -/
def normalizedRows (test : A.tests.Test → schwartzSubmodule T.d)
    (hc : Continuous[_, schwartzTopology T.d] test)
    (index : R.cartanZeroLieAlgebra H → A.tests.Index)
    (he : ∀ c (f : A.tests.Test), ∀ᶠ z in 𝓝[T.directions c] 0,
      A.tests.eval (index z) (A.proj f) =
        T.normalized (T.x.val.1 * R.cartanZeroExpToSubgroup T.connected T.cartan.1 z)
          (test f).val) : T.Rows A where
  test := test
  continuous := hc
  index := index
  scale c := (T.exists_normalization c).choose
  ne c := (T.exists_normalization c).choose_spec.1
  eval c f := by
    filter_upwards [he c f, (T.exists_normalization c).choose_spec.2] with z hz h
    exact hz.trans (h (test f).val)

end Langlands.Endoscopy.GeometricTransfer.Cayley.Source
