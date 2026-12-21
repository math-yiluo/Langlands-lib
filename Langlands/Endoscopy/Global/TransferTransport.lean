import Langlands.Endoscopy.Global.MatchingTensor

/-! # Transport of transfer and its transpose by local operators -/

noncomputable section

open Langlands.RestrictedTensor
open scoped Classical

namespace Langlands.Endoscopy.Global

universe w u v
variable {ι : Type w} {A B C D : OrbitalFamily.{w,u,v} ι}

namespace OrbitalFamily

/-- A family of test maps compatible with orbital equivalence and the reference tests. -/
structure TestMap (A C : OrbitalFamily.{w,u,v} ι) where
  op : ∀ i, A.Local i →ₗ[ℂ] C.Local i
  descends : ∀ i, (A.atPlace i).kernel ≤ LinearMap.ker ((C.atPlace i).classOf.comp (op i))
  units : ∀ᶠ i in Filter.cofinite, op i (A.unit i) = C.unit i

namespace TestMap

variable (U : A.TestMap C)

def id (A : OrbitalFamily.{w,u,v} ι) : A.TestMap A where
  op _ := LinearMap.id
  descends i := by
    change (A.atPlace i).kernel ≤ LinearMap.ker (A.atPlace i).kernel.mkQ
    rw [Submodule.ker_mkQ]
  units := Filter.Eventually.of_forall fun _ => rfl

def localQ (i : ι) : A.LocalQ i →ₗ[ℂ] C.LocalQ i :=
  (A.atPlace i).kernel.liftQ ((C.atPlace i).classOf.comp (U.op i)) (U.descends i)

@[simp] theorem localQ_classOf (i : ι) (x : A.Local i) :
    U.localQ i ((A.atPlace i).classOf x) = (C.atPlace i).classOf (U.op i x) := rfl

theorem unitsQ : ∀ᶠ i in Filter.cofinite, U.localQ i (A.unitQ i) = C.unitQ i :=
  U.units.mono fun i h => congrArg (C.atPlace i).classOf h

variable (E E' : Finset ι)

def finite : A.At E →ₗ[ℂ] C.At E := PiTensorProduct.map (fun i : E => U.op i)

def finiteQ : A.AtQ E →ₗ[ℂ] C.AtQ E := PiTensorProduct.map (fun i : E => U.localQ i)

def adelic : A.Test E →ₗ[ℂ] C.Test E' :=
  RestrictedTensor.map E E' A.unit C.unit U.op U.units

def adelicQ : A.Q E →ₗ[ℂ] C.Q E' :=
  RestrictedTensor.map E E' A.unitQ C.unitQ U.localQ U.unitsQ

@[simp] theorem classAt_finite (x : A.At E) :
    C.classAt E (U.finite E x) = U.finiteQ E (A.classAt E x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (U.finiteQ E)]
  unfold classAt finite finiteQ
  rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  rfl

@[simp] theorem classOf_adelic (x : A.Test E) :
    C.classOf E' (U.adelic E E' x) = U.adelicQ E E' (A.classOf E x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (U.adelicQ E E')]
  unfold classOf adelic adelicQ
  rw [RestrictedTensor.map_comp, RestrictedTensor.map_comp]
  rfl

@[simp] theorem id_finite (x : A.At E) : (id A).finite E x = x := by
  unfold finite id
  rw [PiTensorProduct.map_id]
  rfl

@[simp] theorem id_adelic (x : A.Test E) : (id A).adelic E E x = x := by
  unfold adelic id
  rw [RestrictedTensor.map_id]
  rfl

end TestMap
end OrbitalFamily

namespace MatchingFamily

variable {M : MatchingFamily A B} {N : MatchingFamily C D} {E E' : Finset ι}
  {U : A.TestMap C} {W : B.TestMap D}

/-- Local matching is taken to local matching, for all representatives. -/
def Transports (M : MatchingFamily A B) (N : MatchingFamily C D)
    (U : A.TestMap C) (W : B.TestMap D) : Prop :=
  ∀ i x y, M.MatchesLocal i x y → N.MatchesLocal i (U.op i x) (W.op i y)

namespace Transports

variable (t : M.Transports N U W) (H : M.Inputs E) (K : N.Inputs E')

include t

theorem intertwines_local (i : ι) :
    (W.localQ i).comp (H.localMap i) = (K.localMap i).comp (U.localQ i) := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (A.atPlace i).kernel.mkQ_surjective q
  obtain ⟨y, e⟩ := H.existsMatches i x
  change W.localQ i (H.localMap i ((A.atPlace i).classOf x)) = _
  rw [← (H.matchesLocal_iff i x y).mp e]
  exact (K.matchesLocal_iff i _ _).mp (t i x y e)

theorem intertwinesAt (V : Finset ι) :
    (W.finiteQ V).comp (H.transferAt V) = (K.transferAt V).comp (U.finiteQ V) := by
  unfold OrbitalFamily.TestMap.finiteQ Inputs.transferAt
  rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  exact congrArg PiTensorProduct.map (funext fun i : V => t.intertwines_local H K i)

theorem intertwines : (W.adelicQ E E').comp H.transfer = K.transfer.comp (U.adelicQ E E') := by
  rw [H.transfer_eq_map, K.transfer_eq_map]
  unfold OrbitalFamily.TestMap.adelicQ
  rw [RestrictedTensor.map_comp, RestrictedTensor.map_comp]
  congr 1
  exact funext (t.intertwines_local H K)

include H K

theorem finite {V : Finset ι} {x : A.At V} {y : B.At V} (h : M.MatchesAt V x y) :
    N.MatchesAt V (U.finite V x) (W.finite V y) := by
  rw [K.matchesAt_iff, W.classAt_finite, U.classAt_finite, (H.matchesAt_iff V x y).mp h,
    ← LinearMap.comp_apply, t.intertwinesAt H K]
  rfl

theorem adelic {x : A.Test E} {y : B.Test E} (h : M.Matches x y) :
    N.Matches (U.adelic E E' x) (W.adelic E E' y) := by
  rw [K.matches_iff, W.classOf_adelic, U.classOf_adelic, (H.matches_iff x y).mp h,
    ← LinearMap.comp_apply, t.intertwines H K]
  rfl

/-- Apply a stable linear functional after the change of target. -/
theorem transpose (s : D.Q E' →ₗ[ℂ] ℂ) :
    (s.comp K.transfer).comp (U.adelicQ E E') = (s.comp (W.adelicQ E E')).comp H.transfer := by
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, t.intertwines H K]

end Transports
end MatchingFamily
end Langlands.Endoscopy.Global
