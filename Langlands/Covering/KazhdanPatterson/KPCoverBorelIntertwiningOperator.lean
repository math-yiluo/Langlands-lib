import Langlands.Covering.KazhdanPatterson.KPCoverBorelIntertwining
import Langlands.Covering.KazhdanPatterson.KPCoverBorelWeylParameters
import Langlands.Global.AdelicIntertwiningParameterShift

/-! # The standard Borel intertwining operator in diagonal parameters -/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

local notation "pStd" => StandardParabolicFamily.p (family K r) (kpBorelIndex K r)
local notation "uStd" => StandardParabolicFamily.iU (family K r) (kpBorelIndex K r)
local notation "lStd" => StandardParabolicFamily.l (family K r) (kpBorelIndex K r)
local notation "hK" => isIwasawaCompact_p_blockIndex K r (BlockShape.singletons r)

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance kpStandardBorelRadical_affine :
    IsAffine ((family K r).U (kpBorelIndex K r)).X.left :=
  isAffine_left_of_isClosedSubgroup K (uStd ≫ pStd) (by
    unfold IsClosedSubgroup
    infer_instance)

private local instance : MeasurableSpace (Adeles K) := borel _

variable {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension) (hpowers : ∀ a : A, a ^ n = 1)
  (s : Equiv.Perm (Fin r))

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

/-- The standard Borel operator with the output twist removed, evaluated in diagonal
character parameters. -/
def kpStandardBorelIntertwiningOperator (f : E → ℂ) (ν : Fin r → ℂ) (g : E) : ℂ :=
  intertwiningOperator hK hK (kpCoverProjection D) (kpCoverRationalLift D σ)
    uStd lStd uStd (kpStandardBorelUnipotentLift D hpowers)
    (kpBorelLeviWeylMap K r s) (kpBorelLeviProjection K r)
    (permPoint (CommRingCat.of K) s) f (kpBorelParameter K r ν) g

variable {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x)
  {ω : kpPowerCenterPreimage D c →* ℂˣ} {f : D.cocycle.Extension → ℂ}

set_option maxHeartbeats 900000 in
/-- The matrix intertwining integral of a flat section is the twist of the standard
Borel operator at the permuted parameter. -/
theorem borelIntertwiningIntegral_eq_twist_kpStandardBorelIntertwiningOperator
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω)
    (haar : Measure (Adeles K)) (hhaar : IsCovolumeOneAdeleHaar haar)
    (ν : Fin r → ℂ) (g : E) {t : Fin r → Ideles K}
    (ht : IsBorelIwasawaDiagonal (p g) t) :
    letI := D.adelicTopology
    borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ)
        haar s (flatBorelFamily p f ν) g =
      borelHeightCharacter (kpWeylParameter s ν) t *
        kpStandardBorelIntertwiningOperator D σ hpowers s f ν g := by
  let := D.adelicTopology
  have hmat : GeneralLinearGroupPoints.adelicEquiv K r (kpCoverProjection D g) = p g :=
    (GeneralLinearGroupPoints.adelicEquiv K r).apply_symm_apply (p g)
  let lam := kpBorelParameter K r (kpWeylParameter s ν)
  let x := kpCoverProjection D g
  have hheight : (hK).heightPower lam x = borelHeightCharacter (kpWeylParameter s ν) t :=
    heightPower_kpBorelParameter K r _ _ (by rwa [hmat])
  rw [← kpStandardBorelIntertwiningIntegral_eq_borelIntertwiningIntegral D σ hpowers s
      hOpen hπ hσ hf haar hhaar ν g, kpStandardBorelIntertwiningOperator, intertwiningOperator,
    weylParameter_kpBorelParameter, ← hheight]
  change kpStandardBorelIntertwiningIntegral D σ hpowers s f ν g =
    (hK).heightPower lam x * ((hK).heightPower (-lam) x *
      kpStandardBorelIntertwiningIntegral D σ hpowers s f ν g)
  rw [← mul_assoc, mul_comm ((hK).heightPower lam x) ((hK).heightPower (-lam) x),
    (hK).heightPower_neg_mul_self, one_mul]

/-- The standard Borel operator satisfies the formula for a KP intertwining continuation
at every parameter, hence also on a sufficiently regular chamber. -/
theorem isKPIntertwiningContinuation_kpStandardBorelIntertwiningOperator
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω)
    (haar : Measure (Adeles K)) (hhaar : IsCovolumeOneAdeleHaar haar) :
    letI := D.adelicTopology
    IsKPIntertwiningContinuation p
      (borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ) haar s)
      s f (kpStandardBorelIntertwiningOperator D σ hpowers s f) := by
  let := D.adelicTopology
  refine ⟨0, fun ν _ F hF g t ht => ?_⟩
  rw [hF.eq_flatBorelFamily]
  exact borelIntertwiningIntegral_eq_twist_kpStandardBorelIntertwiningOperator
    D σ hpowers s hOpen hπ hσ hf haar hhaar ν g ht

end Langlands.KazhdanPatterson
