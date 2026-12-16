import Langlands.Representation.RealReductive.InducingCartanCharacter
import Langlands.Representation.RealReductive.DiscreteSeriesExponentialGerms
import Langlands.Representation.RealReductive.CartanLeviClassGeometry
import Langlands.Representation.RealReductive.CartanLocalHaar
import Langlands.Representation.RealReductive.InducedCharacterGrowth
import Langlands.Representation.RealReductive.LimitSimpleCartanExpansion

/-! # Cartan expansions of induction at split exponent zero -/

noncomputable section
open Langlands.LinearLieGroup Filter MeasureTheory
open scoped Topology Classical Langlands.RealReductive
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.RealReductive.ParabolicPair
open private Langlands.RealReductive.RealReductiveGroup.isThetaStableCartan_conj_compact from
  Langlands.Representation.RealReductive.CartanLeviClassGeometry
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {h : LieSubalgebra ℝ R.lieAlgebra}
  {ξ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ} {χ : R.envelopingCenter →ₐ[ℂ] ℂ}
  {Θδ : P.zeroLevi.zeroGroup → ℂ}

set_option maxHeartbeats 800000 in
/-- Pull back an expansion of the inducing character along a translated
ambient Cartan exponential in the Levi. -/
theorem InducesCartanCharacter.hasExponentialGerm_of_levi (hc : P.InducesCartanCharacter 0 ξ χ)
    (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
    (hg : P.zeroLevi.HasCartanExponentialGerms (P.normalizedZeroLeviCharacter Θδ) ξ)
    (z : P.leviSubgroup) (hz : R.IsRegular (z : G)) (hf : ∀ X ∈ h, R.adjoint (z : G) X = X)
    (w : h → P.leviSubgroup) (hw : ∀ X, (w X : G) = (z : G) * R.cartanSlice h X) :
    HasExponentialGerm (R.RepresentsCartanCharacter hh.1 χ)
      (fun X => P.inducingCharacterTerm Θδ 0 (w X)) := by
  obtain ⟨T,e,ht,hm,he⟩ := P.exists_cartanLeviSplitting hR hh hz hf
  let L := (LinearMap.snd ℝ P.splitPart T).comp e.symm.toLinearMap
  refine (hg.pullback ht (P.isRegular_zeroLeviPart hR hz) hm L
    (LinearMap.continuous_of_finiteDimensional _) (fun l hl => hc.zero he ht.1 hh.1 hl)).congr ?_
  refine Eventually.of_forall fun X => ?_
  dsimp only
  rw [P.inducingCharacterTerm_eq_normalized, he.zeroLeviPart_mul_cartanSlice z _ X (hw X),
    show (0 : P.ComplexDual) (P.splitCoord (w X)) = 0 from rfl, Complex.exp_zero, mul_one]
  rfl

namespace IsCartanLeviFamily
variable {J : Type v} {k : J → R.maximalCompact} (hk : P.IsCartanLeviFamily h k)
  (h₀ : R.zeroGroup = ⊤) (hh : R.IsThetaStableCartan h) (y : R.cartanSubgroup h)

/-- One summand of the Cartan induction formula along a translated Cartan chart. -/
def inducingTermChart (Θδ : P.zeroLevi.zeroGroup → ℂ) (j : J) (X : h) : ℂ :=
  P.inducingCharacterTerm Θδ 0 (hk.point (y * R.fullCartanExp h₀ hh X) j)

set_option maxHeartbeats 1000000 in
theorem hasExponentialGerm_inducingTermChart (hR : R.IsConnectedRealPoints)
    (hc : P.InducesCartanCharacter 0 ξ χ)
    (hg : P.zeroLevi.HasCartanExponentialGerms (P.normalizedZeroLeviCharacter Θδ) ξ)
    (hy : R.IsRegular (y : G)) (j : J) :
    HasExponentialGerm (R.RepresentsCartanCharacter hh.1 χ) (hk.inducingTermChart h₀ hh y Θδ j) := by
  let r := (k j : G)
  let H := R.conjSubalgebra r h
  let f := R.cartanConjLieEquiv (show R.conjSubalgebra r h = H from rfl)
  have hH : R.IsThetaStableCartan H :=
    Langlands.RealReductive.RealReductiveGroup.isThetaStableCartan_conj_compact hh (k j)
  let z := hk.point y j
  have hz : R.IsRegular (z : G) := (R.isRegular_conjugate_iff (k j) (y : G)).mpr hy
  have hf : ∀ X ∈ H, R.adjoint (z : G) X = X := by
    intro X hX
    obtain ⟨Z,hZ⟩ := f.surjective ⟨X,hX⟩
    have he : R.adjoint r Z = X := congrArg Subtype.val hZ
    change R.adjoint (r * (y : G) * r⁻¹) X = X
    rw [← he, R.adjoint_conjugate_apply, R.mem_cartanSubgroup.mp y.property _ Z.property]
  let w (X : H) := hk.point (y * R.fullCartanExp h₀ hh (f.symm X)) j
  have hw (X : H) : (w X : G) = (z : G) * R.cartanSlice H X := by
    obtain ⟨Z,rfl⟩ := f.surjective X
    unfold w
    rw [LieEquiv.coe_toLieHom, f.symm_apply_apply]
    change r * (y.val.val * R.exp Z) * r⁻¹ = r * y.val.val * r⁻¹ * R.exp (R.adjoint r Z)
    rw [R.exp_adjoint_apply]
    group
  have hterm := hc.hasExponentialGerm_of_levi hR hH hg z hz hf w hw
  refine (hterm.comp f.toLinearEquiv.toLinearMap (LinearMap.continuous_of_finiteDimensional _)
    (fun _ hl => hl.conj (connectedRealPointsInnerType _ _ R hR) hh.1
      (show R.conjSubalgebra r h = H from rfl))).congr ?_
  refine Eventually.of_forall fun X => ?_
  change P.inducingCharacterTerm Θδ 0 (w (f X)) = _
  unfold w
  rw [f.symm_apply_apply]
  rfl

end IsCartanLeviFamily

variable (P) [MeasurableSpace G] [BorelSpace G]

set_option maxHeartbeats 1250000 in
/-- Simple expansions with polynomial Weyl bound for the induced character at
split exponent zero, from exponential germs of the zero Levi character. -/
theorem hasPolynomialCartanExpansions_of_induction_zero (hR : R.IsConnectedRealPoints)
    (h₀ : R.zeroGroup = ⊤) {δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
    (hd : P.IsBasicData δ 0) {μM : Measure P.zeroLevi.zeroGroup} [μM.IsHaarMeasure]
    {χM : P.zeroLevi.splitComponent →* ℂˣ}
    (hδ : IsRegularCharacterFunction (R := P.zeroLevi) δ χM μM Θδ)
    (hc : P.InducesCartanCharacter 0 ξ χ)
    (hg : P.zeroLevi.HasCartanExponentialGerms (P.normalizedZeroLeviCharacter Θδ) ξ)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := R) (P.normalizedInduction δ 0) 1 μ Θ) :
    R.HasPolynomialCartanExpansions (Θ ∘ (R.fullSliceEquiv h₀).symm) χ := by
  have hI := connectedRealPointsInnerType _ _ R hR
  have hsum := P.isFiniteTemperedCharacterSum_of_basic hR h₀ hd (fun _ _ => rfl) hΘ
  refine ⟨RealReductiveGroup.hasSimpleCartanExpansions_of_exponentialGerm h₀ ?_,
    hsum.hasPolynomialWeylBound hI h₀⟩
  intro t ht y hy
  obtain ⟨J,hJ,k,hk⟩ := P.exists_isCartanLeviFamily hR h₀ ht
  have hχ : ∀ (a : R.splitComponent) (x : (P.normalizedInduction δ 0).Space),
      (P.normalizedInduction δ 0).action (a : G) x =
        (↑(((1 : R.splitComponent →* ℂˣ) a)⁻¹) : ℂ) • x := by
    intro a x
    rw [R.splitComponent_coe_eq_one h₀ hI a, map_one]
    simp
  have hterm := HasExponentialGerm.sum Finset.univ (fun j _ =>
    hk.hasExponentialGerm_inducingTermChart h₀ ht y hR hc hg hy j)
  refine hterm.congr ?_
  have hcont : Continuous (fun X : t => (y : G) * R.cartanSlice t X) :=
    continuous_const.mul (R.continuous_exp.comp continuous_subtype_val)
  have hr : ∀ᶠ X : t in 𝓝 0, R.IsRegular ((y : G) * R.cartanSlice t X) :=
    (hcont.continuousAt.eventually (R.isOpen_regularSet.eventually_mem
      (by dsimp only; rw [R.cartanSlice_zero, mul_one]; exact hy)))
  filter_upwards [hr] with X hX
  exact (hk.inducedCartanCharacter_eq_sum hR h₀ ht hd hδ hχ hΘ
    (y * R.fullCartanExp h₀ ht X) hX).symm

end Langlands.RealReductive.ParabolicPair
