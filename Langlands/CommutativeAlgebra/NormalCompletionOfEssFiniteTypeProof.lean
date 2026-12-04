import Langlands.CommutativeAlgebra.NormalCompletionOfEssFiniteTypeStatement
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.Submodule
import WeilConjectures.RingTheory.AdicCompletionNoetherian
import WeilConjectures.RingTheory.AdicCompletionRingEquiv
import WeilConjectures.RingTheory.CompleteLocalGRing
import WeilConjectures.RingTheory.FiniteTypeGRing
import WeilConjectures.RingTheory.NormalOfFlatNormalFibers
import WeilConjectures.RingTheory.RegularRingEquiv
import WeilConjectures.RingTheory.RegularRingNormal

/-! # Analytic normality over a complete Noetherian local base -/

universe u

namespace Langlands.CommutativeAlgebra

/-- A local essentially finite type algebra over a G-ring has a regular
maximal-ideal completion map. -/
private theorem isRegular_completion_of_essFiniteType
    (R A : Type u) [CommRing R] [CommRing A] [IsLocalRing A]
    [Algebra R A] [Algebra.EssFiniteType R A] (hR : IsGRing R) :
    (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)).IsRegular := by
  obtain ⟨B, M, hfinite, hloc⟩ :=
    (Algebra.essFiniteType_iff_exists_subalgebra R A).mp inferInstance
  let : Algebra.FiniteType R B := hfinite
  let : IsLocalization M A := hloc
  have hB : IsGRing B := isGRing_of_finiteType hR
  let m := IsLocalRing.maximalIdeal A
  let q := m.comap (algebraMap B A)
  let : q.IsPrime := Ideal.comap_isPrime (algebraMap B A) m
  let : IsLocalization.AtPrime A m := IsLocalization.self fun _ hx =>
    IsLocalRing.notMem_maximalIdeal.mp (Ideal.mem_primeCompl_iff.mp hx)
  let : IsLocalization.AtPrime A q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M (T := A) m
  let e : Localization.AtPrime q ≃+* A :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) A).toRingEquiv
  obtain ⟨ehat, hcomm⟩ := AdicCompletion.exists_ringEquiv
    (IsLocalRing.maximalIdeal (Localization.AtPrime q)) m e
    (IsLocalRing.map_ringEquiv_maximalIdeal e).symm
  exact RingHom.IsRegular.of_ringEquiv _ _ e ehat hcomm (hB.2 q)

/-- The trivial field extension in the geometric regularity test gives
regularity, hence normality, of the original algebra. -/
private theorem normal_of_geometricallyRegular
    {k F : Type u} [Field k] [CommRing F] [Algebra k F]
    (hF : Algebra.IsGeometricallyRegular k F) : IsNormalRing F := by
  let : IsRegularRing (TensorProduct k k F) := hF.2 k
  let : IsRegularRing F :=
    IsRegularRing.of_ringEquiv (Algebra.TensorProduct.lid k F).toRingEquiv
  exact IsRegularRing.isNormalRing F

/-- A normal local algebra essentially of finite type over a complete Noetherian
local ring is normal after completion at its maximal ideal. -/
theorem normalCompletionOfEssFiniteType : NormalCompletionOfEssFiniteTypeStatement.{u} := by
  intro R A _ _ _ _ _ _ _ _ hA
  let m := IsLocalRing.maximalIdeal A
  let : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing R A
  let : IsNoetherianRing (AdicCompletion m A) := AdicCompletion.isNoetherianRing m
  have hregular := isRegular_completion_of_essFiniteType R A
    (isGRing_of_isNoetherianRing_of_isAdicComplete R)
  refine RingHom.normal_of_flat_normal_fibers
    (algebraMap A (AdicCompletion m A)) hregular.1 ?_ hA
  intro p hp
  exact normal_of_geometricallyRegular (hregular.2 p)

end Langlands.CommutativeAlgebra
