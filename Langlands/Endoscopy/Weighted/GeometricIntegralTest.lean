import Langlands.Endoscopy.Weighted.GeometricFixedCosets
import Langlands.Endoscopy.Weighted.RationalOrbitCells

/-! # The geometric integral test on a restricted product -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup
open MulAction
universe u v w r s t l
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section Local
variable {G : Type u} [Group G] {S : LangSubgroup G} {J : Type u} [CommGroup J]
  {I : Type t} (O : S.LocalOrbits J I)

/-- A Frobenius-invariant integral test at the full level which pulls back
to the given local test at the fixed level. -/
structure LocalOrbits.GeometricTest where
  keep : G ⧸ S.integral → Prop
  pull : ∀ x, keep (Subgroup.quotientMapOfLE S.fixed_le x) ↔ O.test x
  frob : ∀ y, keep (S.frobCoset y) ↔ keep y

variable {O} (H : O.GeometricTest)

theorem LocalOrbits.GeometricTest.stable (a : J) (y : G ⧸ S.integral) :
    H.keep (O.embed a • y) ↔ H.keep y := by
  induction y using QuotientGroup.induction_on with
  | _ g =>
    exact (H.pull (O.embed a • (QuotientGroup.mk g : G ⧸ S.fixed))).trans
      ((O.stable _ _).trans (H.pull (QuotientGroup.mk g)).symm)

namespace RationalChart
variable {F : Type v} [Field F] {D : LieSumData.{v,w,r,s,t,l} F} {K : Subgroup D.G}
  {X : Type*} [MulAction G X] (P : S.RationalChart J D K X)
  (hi : ∀ k ∈ S.integral, ∀ y, k • y ∈ P.lattice ↔ y ∈ P.lattice)
  (hf : ∀ y, P.sigma y ∈ P.lattice ↔ y ∈ P.lattice)

include hi in
private theorem integral_test_mk (g : G) :
    (QuotientGroup.mk g : G ⧸ S.integral).out⁻¹ • P.base ∈ P.lattice ↔
      g⁻¹ • P.base ∈ P.lattice := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (s := S.integral) g
  rw [hk, mul_inv_rev, mul_smul, hi _ (S.integral.inv_mem k.property)]

/-- The lattice test on geometric inverse translates. -/
def geometricTest : P.orbits.GeometricTest where
  keep y := y.out⁻¹ • P.base ∈ P.lattice
  pull x := by
    induction x using QuotientGroup.induction_on with
    | _ g => exact (P.integral_test_mk hi g).trans (P.test_mk g).symm
  frob y := by
    induction y using QuotientGroup.induction_on with
    | _ g =>
      change (QuotientGroup.mk (S.frob g) : G ⧸ S.integral).out⁻¹ • P.base ∈ P.lattice ↔ _
      rw [P.integral_test_mk hi, P.integral_test_mk hi, ← hf (g⁻¹ • P.base),
        P.compat, P.fixed_base, map_inv]

end RationalChart
end Local

section Restricted
variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)] (S : ∀ i, LangSubgroup (G i))
  {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}

/-- Placewise invertibility reflecting integral membership gives an
automorphism on the full adelic cosets. -/
theorem restricted_frobCoset_bijective (hb : ∀ i, Function.Bijective (S i).frob)
    (hi : ∀ i g, (S i).frob g ∈ (S i).integral → g ∈ (S i).integral) :
    Function.Bijective (restricted S).frobCoset := by
  apply (restricted S).frobCoset_bijective _ (fun g hg i => hi i (g i) (hg i))
  constructor
  · intro a b hab
    exact RestrictedProduct.ext _ _ fun i => (hb i).1 (congrArg (fun x : Adeles S => x i) hab)
  · intro a
    choose b h using fun i => (hb i).2 (a i)
    have H := a.property.mono fun i ha => hi i (b i) (by rw [h]; exact ha)
    exact ⟨RestrictedProduct.mk b H, RestrictedProduct.ext _ _ h⟩

def geometricLocalize (x : Adeles S ⧸ (restricted S).integral) (i : V) : G i ⧸ (S i).integral :=
  QuotientGroup.mk (x.out i)

theorem geometricLocalize_mk (g : Adeles S) (i : V) :
    geometricLocalize S (QuotientGroup.mk g) i = QuotientGroup.mk (g i) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (s := (restricted S).integral) g
  rw [geometricLocalize, hk, RestrictedProduct.mul_apply]
  exact QuotientGroup.mk_mul_of_mem _ (k.property i)

namespace OrbitFamily
variable {S} (R : OrbitFamily S J I) (H : ∀ i, (R.place i).GeometricTest)

/-- Simultaneous geometric lattice tests. -/
def geometricIntegral (x : Adeles S ⧸ (restricted S).integral) : Prop :=
  ∀ i, (H i).keep (geometricLocalize S x i)

theorem geometricIntegral_pull (x : Adeles S ⧸ (restricted S).fixed) :
    R.geometricIntegral H (Subgroup.quotientMapOfLE (restricted S).fixed_le x) ↔ R.test x := by
  induction x using QuotientGroup.induction_on with
  | _ g =>
    apply forall_congr'
    intro i
    rw [Subgroup.quotientMapOfLE_apply_mk, geometricLocalize_mk, localize_mk]
    exact (H i).pull (QuotientGroup.mk (g i))

theorem geometricIntegral_smul (a : R.center) (x : Adeles S ⧸ (restricted S).integral) :
    R.geometricIntegral H (R.embed a • x) ↔ R.geometricIntegral H x := by
  induction x using QuotientGroup.induction_on with
  | _ g =>
    apply forall_congr'
    intro i
    change (H i).keep (geometricLocalize S (QuotientGroup.mk (R.embed a * g)) i) ↔ _
    rw [geometricLocalize_mk, geometricLocalize_mk]
    exact (H i).stable (a i) (QuotientGroup.mk (g i))

theorem geometricIntegral_frob (x : Adeles S ⧸ (restricted S).integral) :
    R.geometricIntegral H ((restricted S).frobCoset x) ↔ R.geometricIntegral H x := by
  induction x using QuotientGroup.induction_on with
  | _ g =>
    apply forall_congr'
    intro i
    change (H i).keep (geometricLocalize S (QuotientGroup.mk ((restricted S).frob g)) i) ↔ _
    rw [geometricLocalize_mk, geometricLocalize_mk]
    exact (H i).frob (QuotientGroup.mk (g i))

end OrbitFamily
end Restricted
end Langlands.Endoscopy.Weighted.LangSubgroup
