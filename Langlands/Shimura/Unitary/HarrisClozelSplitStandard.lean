import Langlands.Shimura.Unitary.HarrisClozelLevelTransport
import Langlands.Shimura.Unitary.HarrisClozelGlobalJLStatement
import Langlands.GroupScheme.FiniteAlgebraSplitLocalChart
import Langlands.Algebra.MatrixAlgEquivInnerProof

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open Langlands.HarmonicAnalysis
open Langlands.Automorphic Langlands.Global Langlands.GroupScheme Langlands.Unramified
open FiniteAlgebraUnits.PlaceChart MeasureTheory Langlands.Hecke Langlands.Correspondence
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal LevelHecke UnitaryFundamentalLemma FiniteUnitary

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  {w : Global.FinitePlace F} {r : ℕ}
  (s : CompletedAlgebra F A w ≃ₐ[FiniteCompletion F w]
    Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F w))

local notation "G" => PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w)
local notation "P" => CompletionPadic.padicField w
local notation "e" => matrixMulEquiv A w r s
local notation "J" => integralOpenSubgroup A w r s

/-- The split local transfer agrees with the pullback in every matrix chart. -/
theorem IsSplitLocalTransfer.equiv {X Y : ModuleCat ℂ}
    {π : Representation ℂ (FiniteLocalGL F (r + 1) w) X}
    {τ : Representation ℂ G Y} (h : IsSplitLocalTransfer (A := A) w X π Y τ) :
    Nonempty (Representation.Equiv (π.comp (e).toMonoidHom) τ) := by
  obtain ⟨t, ⟨a⟩⟩ := h
  obtain ⟨u, hu⟩ := Langlands.MatrixAlgebra.exists_unit_conj_of_charts t s
  have he (g : G) : e g = u * matrixMulEquiv A w r t g * u⁻¹ := by
    apply Units.ext
    exact hu _
  let b := LinearEquiv.ofBijective (π u⁻¹) (π.apply_bijective u⁻¹)
  refine ⟨(Representation.Equiv.mk (ρ := π.comp (e).toMonoidHom)
    (σ := π.comp (matrixMulEquiv A w r t).toMonoidHom) b ?_).trans a⟩
  intro g
  change π u⁻¹ * π (e g) = π (matrixMulEquiv A w r t g) * π u⁻¹
  rw [← map_mul, ← map_mul, he]
  congr 1
  group

/-- The pullback of a standard spherical element along a matrix splitting. -/
def splitStandard (i : Fin (r + 2)) (g : G) : ℂ :=
  standardHeckeElement P r i (e g)

theorem splitStandard_rational (i : Fin (r + 2)) :
    IsRationalLevelTest (J).toSubgroup (splitStandard s i) := by
  let _ : TopologicalSpace (FiniteLocalGL F (r + 1) w) := (P).canonicalGeneralLinearTopology (r + 1)
  let _ : T2Space (FiniteLocalGL F (r + 1) w) := (P).canonicalGeneralLinearT2Space (r + 1)
  let _ : IsTopologicalGroup (FiniteLocalGL F (r + 1) w) :=
    (P).canonicalGeneralLinearTopologicalGroup (r + 1)
  have h := isRationalLevelTest_hecke (sphericalOpenSubgroup_isCompact P r)
    (rationalStandardHecke P r i)
  have he : splitStandard s i = complexHeckeFunction (rationalStandardHecke P r i) ∘
      splitChart A w r s := funext fun g => (rationalStandardHecke_apply P r i (e g)).symm
  rw [he]
  exact h.comap (splitChart A w r s) fun g hg => (mem_integralOpenSubgroup_iff A w r s g).mp hg

theorem splitStandard_zero (g : G) :
    splitStandard s 0 g = ((J) : Set G).indicator (fun _ => (1 : ℂ)) g := by
  classical
  let _ : TopologicalSpace (FiniteLocalGL F (r + 1) w) := (P).canonicalGeneralLinearTopology (r + 1)
  rw [splitStandard, standardHeckeElement_apply, standardDiagonal_zero,
    Hecke.TestFunction.doubleCosetSet_one, Set.indicator_apply, Set.indicator_apply]
  exact if_congr (mem_integralOpenSubgroup_iff A w r s g).symm rfl rfl

/-- The standard test in the split chart with no volume factor. -/
def splitStandardTest (i : Fin (r + 2)) : SchwartzBruhat G :=
  ⟨splitStandard s i, (splitStandard_rational s i).locallyConstant (J).isOpen,
    (splitStandard_rational s i).compact⟩

attribute [local instance] localSphericalRationalAddCommGroup localSphericalContinuousAddCommGroup
  localSphericalSmoothAddCommGroup localSphericalFormsAddCommGroup localSphericalSpaceAddCommGroup

variable (S : LocalRealization F (r + 1) w) {Y : ModuleCat ℂ}
  {τ : Representation ℂ (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w)) Y}
  (h : IsSplitLocalTransfer (A := A) w (ModuleCat.of ℂ S.Space) S.representation Y τ)

include h in
theorem splitStandard_fixed : fixedVectors τ (J).toSubgroup ≠ ⊥ ↔ S.SphericalVectors ≠ ⊥ := by
  obtain ⟨u⟩ := IsSplitLocalTransfer.equiv s h
  exact levelFixed_ne_bot_iff e (mem_integralOpenSubgroup_iff A w r s) u

include h in
theorem splitStandard_scalar (i : Fin (r + 2)) (a : LevelHeckeAlgebra ℚ (J).toSubgroup)
    (ha : complexHeckeFunction a = splitStandard s i) (z : ℂ) :
    (∀ v : fixedVectors τ (J).toSubgroup,
      changeCoefficientRing (J).toSubgroup (algebraMap ℚ ℂ) a • v = z • v) ↔
    (∀ v : S.SphericalVectors, S.standardHeckeOperator i v = z • v) := by
  obtain ⟨u⟩ := IsSplitLocalTransfer.equiv s h
  exact levelScalar_iff_standard S e (mem_integralOpenSubgroup_iff A w r s) u a i (congrFun ha) z

set_option maxHeartbeats 4200000 in
include h in
theorem splitStandard_integrated (m : Measure G) [m.IsHaarMeasure] (hτ : IsSmooth τ)
    (i : Fin (r + 2)) (z : ℂ) :
    integratedAction m τ hτ (splitStandardTest s i) =
        z • integratedAction m τ hτ (splitStandardTest s 0) ↔
      ∀ v : S.SphericalVectors, S.standardHeckeOperator i v = z • v := by
  obtain ⟨a, ha⟩ := (splitStandard_rational s i).exists_hecke (J).isOpen
  have hK := isCompact_integralOpenSubgroup A w r s
  have hi : splitStandardTest s i = rationalTest (J) hK a := by
    apply Subtype.ext
    funext g
    exact (congrFun ha g).symm
  have h0 : splitStandardTest s 0 = TestFunction.subgroupIndicator (J) hK := by
    apply Subtype.ext
    funext g
    exact splitStandard_zero s g
  rw [hi, h0]
  refine (scalar_iff_integrated (J) hK a m τ hτ z).symm.trans ?_
  exact splitStandard_scalar s S h i a ha z

end Langlands.Shimura.HarrisClozel
