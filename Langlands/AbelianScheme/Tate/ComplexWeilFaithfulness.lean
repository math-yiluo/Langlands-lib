import Langlands.AbelianScheme.ComplexIntegralPeriod
import Langlands.AbelianScheme.Tate.FieldRationalFaithfulnessProof
import Langlands.AbelianScheme.Tate.WeilIntegralPerfectness
import Langlands.AbelianScheme.Tate.WeilHom0Pullback
import Langlands.AbelianScheme.Tate.WeilRationalFunctorialityProof
import Langlands.AlgebraicGeometry.Picard.RationalPolarizationCompatibility

/-! # Faithfulness and adjoints of the actual complex Tate Weil pairing -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme

variable (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  {X : AbelianScheme ComplexBase} (u : ComplexExponential X)
  (hX : HasDualScheme X) (geometry : DualSchemeGeometry X hX)
  (MX : LineBundle ((relativeSpace X.X.hom).obj (dualScheme X hX)))
  (evaluation : tensorObj (poincareFamily X hX).obj.carrier MX.obj ≅
    structureSheaf ((relativeSpace X.X.hom).obj (dualScheme X hX)))

local notation "DX" => dualAbelianSchemeFromEvaluation X hX geometry preservation MX
  evaluation stability composition unitCoherence associativity comparison symmetry
local notation "P" => (fun _ : ℕ => True)
set_option quotPrecheck false in
local notation "R" => Γ(complexTest.left, ⊤)
local notation "WX" => Tate.RationalFull X complexTest
local notation "WD" => Tate.RationalFull DX complexTest
local notation "ratPair" => rationalWeilBilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hX MX evaluation compatibility complexTest P
local notation "intPair" => integralWeilBilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hX MX evaluation compatibility complexTest P
local notation "along" => rationalWeilAlongHom0BilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hX geometry MX evaluation compatibility complexTest

include square universality u in
/-- The actual rational Weil pairing over the complex point separates the
actual dual rational Tate module. -/
theorem rationalWeilComplex_separatesRight (y : WD) (hy : ∀ x : WX, ratPair x y = 0) : y = 0 := by
  obtain ⟨N, hN, z, hz⟩ := Tate.exists_nsmul_eq_one_tmul y
  have hz0 (x : GroupScheme.Tate.Full X.toGrp complexTest) : intPair x z = 0 := by
    apply TateTwist.Divisibility.full_toRational_injective R
    rw [map_zero]
    have he := congrArg (ratPair ((1 : ℚ) ⊗ₜ[ℤ] x)) hz
    rw [map_nsmul, hy, nsmul_zero, rationalWeilBilinearMap_tmul, one_mul] at he
    exact he.symm
  have hzero : z = 0 := by
    apply Subtype.ext
    funext j
    have hj : (j.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.property.1.ne'
    have hn := geometricFiniteWeilNondegeneracy preservation square universality composition
      unitCoherence associativity comparison symmetry stability compatibility ComplexBase X hX geometry
      MX evaluation ℂ (𝟙 ComplexBase) j.val hj
    apply hn.2 _
    intro w
    obtain ⟨v, rfl⟩ := (u.periodTorsionMap_surjective j.val j.property.1) w
    have hw := congrArg (TateTwist.Divisibility.evaluation R P j) (hz0 (u.periodTateMap v))
    rw [map_zero] at hw
    exact hw
  rw [hzero, TensorProduct.tmul_zero, ← Nat.cast_smul_eq_nsmul ℚ] at hz
  calc
    y = (N : ℚ)⁻¹ • ((N : ℚ) • y) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul]
    _ = 0 := by rw [hz, smul_zero]

include square universality u in
/-- The actual rational Weil pullback detects the original rational
homomorphism into the dual. -/
theorem rationalWeilAlongHom0Complex_injective : Function.Injective (fun lam : Hom0 X DX => along lam P) := by
  intro lam mu he
  apply Tate.fieldRationalFaithfulness ℂ X DX
  apply LinearMap.ext
  intro y
  change Tate.rationalHomMap complexTest P lam y = Tate.rationalHomMap complexTest P mu y
  apply sub_eq_zero.mp
  apply rationalWeilComplex_separatesRight preservation composition unitCoherence associativity comparison
    symmetry stability square universality compatibility u hX geometry MX evaluation
  intro x
  rw [map_sub, sub_eq_zero]
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) y

variable (additivity : DualSchemeMapAdditivity preservation stability X X hX hX)

local notation "dual0" => dualHom0 preservation composition unitCoherence associativity comparison
  symmetry stability hX hX additivity MX evaluation MX evaluation geometry geometry

include square universality u in
/-- The original dual-adjoint equation for two endomorphisms is equivalent
to the adjoint equation in the actual rational Weil form. -/
theorem rationalWeilAlongHom0Complex_adjoint_iff (lam : Hom0 X DX) (f g : Hom0 X X) :
    (∀ x y : WX, along lam P (Tate.rationalHomMap complexTest P f x) y =
      along lam P x (Tate.rationalHomMap complexTest P g y)) ↔
    comp0 X DX DX lam (dual0 f) = comp0 X X DX g lam := by
  have pair_eq (x y : WX) :
      along lam P (Tate.rationalHomMap complexTest P f x) y =
        along (comp0 X DX DX lam (dual0 f)) P x y := by
    change ratPair (Tate.rationalHomMap complexTest P f x) (Tate.rationalHomMap complexTest P lam y) =
      ratPair x (Tate.rationalHomMap complexTest P (Rationalization.comp X DX DX lam (dual0 f)) y)
    rw [Tate.rationalHomMap_comp complexTest P lam (dual0 f)]
    exact rationalWeilFunctoriality preservation composition unitCoherence associativity comparison symmetry
      stability compatibility ComplexBase X X hX hX geometry geometry MX evaluation MX evaluation
      additivity complexTest P f x (Tate.rationalHomMap complexTest P lam y)
  have pair_eq' (x y : WX) :
      along lam P x (Tate.rationalHomMap complexTest P g y) = along (comp0 X X DX g lam) P x y := by
    change ratPair x (Tate.rationalHomMap complexTest P lam (Tate.rationalHomMap complexTest P g y)) =
      ratPair x (Tate.rationalHomMap complexTest P (Rationalization.comp X X DX g lam) y)
    rw [Tate.rationalHomMap_comp complexTest P g lam]
    rfl
  simp only [pair_eq, pair_eq']
  constructor
  · intro h
    apply rationalWeilAlongHom0Complex_injective preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility u hX geometry MX evaluation
    exact LinearMap.ext fun x => LinearMap.ext fun y => h x y
  · intro h x y
    rw [h]

include square universality u in
/-- For an actual rational algebra action, compatibility of the geometric
polarization with the star is the adjoint property of the Weil form. -/
theorem isInvolutionCompatible_iff_complexWeil {D : Type*} [Ring D] [StarRing D]
    (i : D →+* End0 X) (lam : Hom0 X DX) :
    IsInvolutionCompatible preservation composition unitCoherence associativity comparison
      symmetry stability hX additivity MX evaluation geometry i lam ↔
    ∀ (d : D) (x y : WX), along lam P (Tate.rationalHomMap complexTest P (i d).asHom x) y =
      along lam P x (Tate.rationalHomMap complexTest P (i (star d)).asHom y) := by
  let e (d : D) := rationalWeilAlongHom0Complex_adjoint_iff preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility u hX geometry
    MX evaluation additivity lam (i d).asHom (i (star d)).asHom
  constructor
  · intro h d
    exact (e d).mpr (by simpa only [star_star] using (h (star d)).symm)
  · intro h d
    simpa only [star_star] using ((e (star d)).mp (h (star d))).symm

end Langlands.AbelianScheme
