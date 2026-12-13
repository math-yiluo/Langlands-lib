import Langlands.BaseChange.Unitary.SimilitudeLeviProductExpansion
import Langlands.BaseChange.Unitary.SimilitudeLeviLinearCharacterNorm
import Langlands.BaseChange.Unitary.SimilitudeEtaleSphericalTransfer

/-! # Spherical tests of the leading linear blocks -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open MeasureTheory Set Topology Langlands.GeneralLinear Langlands.Unramified
open scoped BigOperators

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

open private mem_doubleCoset_map_iff mem_doubleCoset_pi from
  Langlands.BaseChange.Unitary.SimilitudeSplitSphericalExpansion

attribute [local instance high] generalLinearBorel
attribute [local instance] generalLinear_borelSpace

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (E : UnramifiedSimilitudeDatum F n)
  (hE : IsField E.base.M) (i : E.base.unitary.W) {k r : ℕ}

local notation "K" => E.base.unitary.B i
local notation "KP" => CharZeroLocalField.padicField K
local notation "KT" => CharZeroLocalField.topologicalData K
local notation "A" => E.coefficientCycle hE i
local notation "D" => E.coefficientCoordinates hE i
local notation "J" => Fin ((A).lengthPred + 1)
local notation "LP" => (A).fieldPadic
local notation "R" => (D).B (A).index

private local instance : T2Space K := (E.base.unitary.localData i).fieldT2

/-- The spherical test at the image of the base block representative. -/
def baseLeadingTest (hk : k = r + 1) (g : GeneralLinear k E.base.M) : SphericalHeckeAlgebra KP r :=
  sphericalDoubleCoset r (E.linearBlockBaseEquiv hE i (r + 1) (hk ▸ g))

/-- The tuple of spherical tests at the cyclic coordinates of the upper representative. -/
def cycleLeadingTests (hk : k = r + 1) (g : GeneralLinear k E.upper.M) :
    J → SphericalHeckeAlgebra LP r :=
  fun j => sphericalDoubleCoset r ((A).linearCoordinates (r + 1) (hk ▸ g) j)

/-- The field base change of the ordered product of the upper tests. -/
def transferredLeadingTest (hk : k = r + 1) (g : GeneralLinear k E.upper.M) :
    SphericalHeckeAlgebra KP r :=
  (A).fieldBaseChange r (List.ofFn (E.cycleLeadingTests hE i hk g)).prod

theorem baseLeadingTest_value (g x : GeneralLinear (r + 1) E.base.M) :
    levelDoubleCoset (E.base.linearBlockLevel (r + 1)) g x =
      sphericalValue r (E.baseLeadingTest hE i rfl g) (E.linearBlockBaseEquiv hE i (r + 1) x) := by
  let e := E.linearBlockBaseEquiv hE i (r + 1)
  have he (y) := (E.linearBlockBaseEquiv_mem_level hE i (r + 1) y).symm
  have hm := mem_doubleCoset_map_iff e.toMulEquiv he g x
  refine Eq.trans ?_ (sphericalDoubleCoset_value KT r (e g) (e x)).symm
  by_cases hx : x ∈ DoubleCoset.doubleCoset g (E.base.linearBlockLevel (r + 1)).subgroup (E.base.linearBlockLevel (r + 1)).subgroup
  · exact (indicator_of_mem hx (fun _ => (1 : ℂ))).trans (indicator_of_mem (hm.mp hx) (fun _ => (1 : ℂ))).symm
  · exact (indicator_of_notMem hx (fun _ => (1 : ℂ))).trans (indicator_of_notMem (mt hm.mpr hx) (fun _ => (1 : ℂ))).symm

theorem cycleLeadingTests_value (g x : GeneralLinear (r + 1) E.upper.M) :
    levelDoubleCoset (E.upper.linearBlockLevel (r + 1)) g x =
      ∏ j, sphericalValue r (E.cycleLeadingTests hE i rfl g j) ((A).linearCoordinates (r + 1) x j) := by
  classical
  let e := (A).linearCoordinates (r + 1)
  let H := (E.upper.linearBlockLevel (r + 1)).subgroup
  let U := TwistedVanDijk.integralGL R (r + 1)
  let Uπ := Subgroup.pi Set.univ (fun _ : J => U)
  have he (y : GeneralLinear (r + 1) E.upper.M) : y ∈ H ↔ e y ∈ Uπ := by
    simp only [Uπ, Subgroup.mem_pi, Set.mem_univ, true_imp_iff]
    exact ((A).linearCoordinates_integral_iff (r + 1) y).symm
  have hm := (mem_doubleCoset_map_iff e.toMulEquiv he g x).trans (mem_doubleCoset_pi _ (e g) (e x))
  change (DoubleCoset.doubleCoset g H H).indicator (fun _ => (1 : ℂ)) x = _
  by_cases hx : x ∈ DoubleCoset.doubleCoset g H H
  · rw [indicator_of_mem hx]
    symm
    apply Finset.prod_eq_one
    intro j _
    exact (sphericalDoubleCoset_value (A).fieldPadicData r (e g j) (e x j)).trans
      (indicator_of_mem (hm.mp hx j) _)
  · obtain ⟨j, hj⟩ := not_forall.mp (mt hm.mpr hx)
    rw [indicator_of_notMem hx]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact (sphericalDoubleCoset_value (A).fieldPadicData r (e g j) (e x j)).trans
      (indicator_of_notMem hj _)

set_option maxHeartbeats 1500000 in
/-- For any base Satake parameter there are compatible block characters
whose transforms give the ordinary and transferred spherical values. -/
theorem exists_leadingCharacters (hk : k = r + 1) (z : Eigenvalues (r + 1))
    (ω : SphericalHeckeAlgebra KP r →ₐ[ℂ] ℂ) (hω : IsSatakeCharacter KP r z ω) :
    ∃ (α : E.base.diagonalBlock k →* ℂˣ) (β : E.upper.diagonalBlock k →* ℂˣ),
      (∀ t, t ∈ (E.base.diagonalBlockLevel k).subgroup → α t = 1) ∧
      (∀ (t : E.base.diagonalBlock k) (s : E.upper.diagonalBlock k),
        E.linearBlockExtend k t.val = orderedNorm (E.linearBlockAction k) E.degree s.val →
        α t = β s) ∧
      (∀ g, E.base.linearBlockSatakeTransform (levelDoubleCoset (E.base.linearBlockLevel k) g) α =
        ω (E.baseLeadingTest hE i hk g)) ∧
      (∀ g, E.upper.linearBlockSatakeTransform (levelDoubleCoset (E.upper.linearBlockLevel k) g) β =
        ω (E.transferredLeadingTest hE i hk g)) := by
  subst k
  obtain ⟨a, rfl⟩ := Eigenvalues.ofTuple_surjective (r + 1) z
  obtain ⟨υ, hυ⟩ := (satakeCharacter _ LP r).1 ((Eigenvalues.ofTuple a).power (A).fieldDegree)
  have hcomp := (A).fieldBaseChange_spec r _ ω υ hω hυ
  rw [Eigenvalues.power_ofTuple] at hυ
  refine ⟨E.linearBlockBaseCharacter hE i r a,
    E.linearBlockCycleCharacter hE i r (fun j => a j ^ (A).fieldDegree),
    fun t ht => E.linearBlockBaseCharacter_eq_one hE i r a t ht,
    E.linearBlockCharacter_eq_of_orderedNorm hE i r a, ?_, ?_⟩
  · intro g
    rw [funext (E.baseLeadingTest_value hE i g)]
    exact E.linearBlockSatakeTransform_eq_base hE i r a ω hω _
  · intro g
    rw [funext (E.cycleLeadingTests_value hE i g),
      E.linearBlockSatakeTransform_eq_cycle hE i r _ υ hυ]
    change _ = (ω.comp ((A).fieldBaseChange r)) (List.ofFn (E.cycleLeadingTests hE i rfl g)).prod
    rw [hcomp, map_list_prod, List.map_ofFn, List.prod_ofFn]
    rfl

set_option maxHeartbeats 900000 in
/-- The upper double coset test and the transferred test satisfy regular
orbital concordance in the coefficient field coordinates. -/
theorem areConcordant_transferredLeadingTest (g : GeneralLinear (r + 1) E.upper.M) :
    AreConcordant (E.coefficientGenerator hE i) E.degree (baseIntegralLinearHaar K (r + 1))
      (etaleIntegralLinearHaar D (r + 1))
      (fun x => levelDoubleCoset (E.upper.linearBlockLevel (r + 1)) g x)
      (fun x => sphericalValue r (E.transferredLeadingTest hE i rfl g) x) := by
  let P (φ : GeneralLinear (r + 1) E.upper.M → ℂ) :=
    AreConcordant (E.coefficientGenerator hE i) E.degree (baseIntegralLinearHaar K (r + 1))
      (etaleIntegralLinearHaar D (r + 1)) φ
      (fun x => sphericalValue r (E.transferredLeadingTest hE i rfl g) x)
  exact (congrArg P (funext (E.cycleLeadingTests_value hE i g))).mpr
    ((A).areConcordant_sphericalTensor (E.coefficientGenerator_cyclic hE i) r
      (E.cycleLeadingTests hE i rfl g))

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
