import Langlands.Shimura.LevelRelativeCohomologyColimit
import Langlands.Representation.Archimedean.RelativeCohomologyCasimirRetraction
import Mathlib.LinearAlgebra.Trace

/-! # Fixed vectors and finite Hecke operators in relative cohomology -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open scoped Classical TensorProduct

namespace Langlands.Shimura.LevelHecke

open CompactOpenLevel

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem exists_fixed_preimage
    {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (U : CompactOpenLevel G) (σ : Representation ℂ G X) (τ : Representation ℂ G Y)
    (hσ : IsSmooth σ) (f : σ.IntertwiningMap τ) (hf : Function.Surjective f)
    (v : fixedVectors τ U.subgroup) :
    ∃ a : fixedVectors σ U.subgroup, f a.val = v.val := by
  have hτ : IsSmooth τ := by
    intro c
    obtain ⟨a, rfl⟩ := hf c
    obtain ⟨O, ha⟩ := hσ a
    refine ⟨O, (Representation.mem_invariants _ _).mpr fun g => ?_⟩
    exact (LinearMap.congr_fun (f.isIntertwining' g.val) a).symm.trans
      (congrArg f ((Representation.mem_invariants _ _).mp ha g))
  obtain ⟨a, ha⟩ := Compact.CharZero.fixedVectorMap_surjective σ τ hσ hτ U.openSubgroup
    U.isCompact f hf v
  exact ⟨a, congrArg Subtype.val ha⟩

variable {G K 𝔩 V E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group K] [LieRing 𝔩] [LieAlgebra ℂ 𝔩]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {σG : Representation ℂ G V}
  (σK : Representation ℂ K V) (σL : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ V)
  (hK : ∀ g k, σG g * σK k = σK k * σG g)
  (hL : ∀ g x, σG g * σL x = σL x * σG g)
  (U : CompactOpenLevel G)

local notation "J" => U.subgroup
local notation "ρJ" => fixedLevelGroupAction J σK hK
local notation "δJ" => fixedLevelLieAction J σL hL

/-- The finite Hecke action on the fixed coefficient space as a coefficient intertwiner. -/
def fixedLevelHeckeCoefficient (t : LevelHeckeAlgebra ℂ J) :
    coefficientIntertwiners ρJ δJ ρJ δJ :=
  ⟨Algebra.lsmul ℂ ℂ (fixedVectors σG J) t, hecke_mem_coefficientIntertwiners J σK σL hK hL t⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem rTensor_action_fixed (P : Subgroup G) (g : P) (y : fixedVectors σG P ⊗[ℂ] E) :
    (σG g.val).rTensor E ((fixedVectors σG P).subtype.rTensor E y) =
      (fixedVectors σG P).subtype.rTensor E y := by
  have h : (σG g.val).comp (fixedVectors σG P).subtype = (fixedVectors σG P).subtype :=
    LinearMap.ext fun v => v.prop g
  exact LinearMap.congr_fun ((LinearMap.rTensor_comp E (σG g.val) _).symm.trans
    (congrArg (fun f => f.rTensor E) h)) y

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem mem_range_rTensor_of_fixed [Module.Finite ℂ E]
    (P : Subgroup G) (v : V ⊗[ℂ] E) (hv : ∀ g : P, (σG g.val).rTensor E v = v) :
    v ∈ LinearMap.range ((fixedVectors σG P).subtype.rTensor E) := by
  let b := Module.Free.chooseBasis ℂ E
  let : Fintype (Module.Free.ChooseBasisIndex ℂ E) := Fintype.ofFinite _
  let c (i : Module.Free.ChooseBasisIndex ℂ E) :=
    (TensorProduct.rid ℂ V).toLinearMap.comp ((b.coord i).lTensor V)
  have hcoord (g : P) (i : Module.Free.ChooseBasisIndex ℂ E) :
      (c i).comp ((σG g.val).rTensor E) = (σG g.val).comp (c i) := by
    apply TensorProduct.ext'
    intro x e
    simp only [c, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul, map_smul]
  let w (i : Module.Free.ChooseBasisIndex ℂ E) : fixedVectors σG P :=
    ⟨c i v, fun g => (LinearMap.congr_fun (hcoord g i) v).symm.trans (congrArg (c i) (hv g))⟩
  refine ⟨∑ i, w i ⊗ₜ b i, ?_⟩
  simpa only [map_sum, LinearMap.rTensor_tmul, Submodule.subtype_apply] using
    (tensor_eq_sum_basis_right b v).symm

variable (pair : HarishChandraPair K 𝔩)
  (ξK : Representation ℂ K E) (ξL : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ E) (q : ℕ)
  [Module.Finite ℂ 𝔩] [Module.Finite ℂ E] (hσ : IsSmooth σG)

local notation "Z" => pair.cocycles (Representation.tprod σK ξK) (lieTensorRepresentation σL ξL) q
local notation "ρZ" => (pair.tensorCocycleSubrepresentation σK σL σG hK hL ξK ξL q).toRepresentation
local notation "ρH" => pair.tensorCohomologyRepresentation σK σL σG hK hL ξK ξL q
local notation "leg" => fixedLevelLeg σK σL hK hL pair ξK ξL q J
local notation "ιj" => tensorRightCoefficientIntertwiners ξK ξL
  (fixedLevelInclusion σK σL hK hL J)
local notation "act(" g ")" => tensorRightCoefficientIntertwiners ξK ξL
  (commutingCoefficientIntertwiner σK σL σG hK hL g)

omit [IsTopologicalGroup G] [Module.Finite ℂ 𝔩] [Module.Finite ℂ E] in
private theorem fixedLevelLeg_mem_fixed (v : pair.tensorCohomology ρJ δJ ξK ξL q) :
    leg v ∈ fixedVectors ρH J := by
  intro g
  have h : coefficientIntertwinersComp ιj (act(g.val)) = ιj := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    exact rTensor_action_fixed J g w
  exact (LinearMap.congr_fun (pair.cohomologyMap_comp ιj (act(g.val)) q) v).symm.trans
    (congrArg (fun f => pair.cohomologyMap f q v) h)

include hσ in
set_option maxHeartbeats 1000000 in
private theorem fixedLevelLeg_surjective_fixed (v : fixedVectors ρH J) : v.val ∈ LinearMap.range leg := by
  let B : Submodule ℂ Z := pair.coboundaries (Representation.tprod σK ξK) (lieTensorRepresentation σL ξL) q
  let mk := @Submodule.mkQ ℂ Z _ _ _ B
  let σZ : Representation ℂ G Z := ρZ
  let F : Representation.IntertwiningMap σZ ρH :=
    ⟨mk, fun _ => LinearMap.ext fun _ => rfl⟩
  have hZ : IsSmooth (R := ℂ) (G := G) (V := Z) σZ := by
    intro a
    obtain ⟨O, hO⟩ := exists_openSubgroup_alternatingMap_mem_range (σG := σG) hσ a.val
    refine ⟨O, (Representation.mem_invariants _ _).mpr fun g => ?_⟩
    apply Subtype.ext
    apply AlternatingMap.ext
    intro x
    obtain ⟨b, hb⟩ := hO O.toSubgroup le_rfl x
    change (σG g.val).rTensor E (a.val x) = a.val x
    rw [← hb]
    exact rTensor_action_fixed O.toSubgroup g b
  have hsurj : Function.Surjective F := Submodule.Quotient.mk_surjective _
  obtain ⟨a, ha⟩ := exists_fixed_preimage (X := Z) U σZ ρH hZ F hsurj v
  have he : mk a.val = v.val := ha
  have hvalues (x : Fin q → 𝔩) : a.val.val x ∈
      LinearMap.range (((fixedLevelInclusion σK σL hK hL J).val).rTensor E) :=
    mem_range_rTensor_of_fixed J (a.val.val x) fun g =>
      congrArg (fun z : Z => z.val x) (a.prop g)
  have hmem : mk a.val ∈ LinearMap.range leg :=
    pair.mk_mem_range_cohomologyMap_of_forall_mem_range ξK ξL q
      (fixedLevelInclusion σK σL hK hL J) Subtype.val_injective a.val hvalues
  exact he ▸ hmem

private def fixedLevelTensorCohomologyEquiv :
    pair.tensorCohomology ρJ δJ ξK ξL q ≃ₗ[ℂ] fixedVectors ρH J := by
  let f := (leg).codRestrict (fixedVectors ρH J) (fixedLevelLeg_mem_fixed σK σL hK hL U pair ξK ξL q)
  exact LinearEquiv.ofBijective f
    ⟨fun _ _ h => fixedLevelLeg_injective σK σL hK hL pair ξK ξL q hσ U (congrArg Subtype.val h),
      fun v => ⟨_, Subtype.ext (Classical.choose_spec
        (fixedLevelLeg_surjective_fixed σK σL hK hL U pair ξK ξL q hσ v))⟩⟩

include hσ in
set_option maxHeartbeats 900000 in
/-- The Hecke trace on fixed vectors of the global relative cohomology agrees with
the trace of the finite Hecke operator on fixed-level relative cohomology. -/
theorem trace_heckeAct_fixed_tensorCohomology (t : LevelHeckeAlgebra ℂ J) :
    LinearMap.trace ℂ _ (heckeAct ρH J J t) =
      LinearMap.trace ℂ _ (pair.cohomologyMap (tensorRightCoefficientIntertwiners ξK ξL
        (fixedLevelHeckeCoefficient σK σL hK hL U t)) q) := by
  let e := fixedLevelTensorCohomologyEquiv σK σL hK hL U pair ξK ξL q hσ
  let a := tensorRightCoefficientIntertwiners ξK ξL (fixedLevelHeckeCoefficient σK σL hK hL U t)
  let u := fun j : G ⧸ J => coefficientIntertwinersComp ιj (act(Quotient.out j))
  have hcoeff : coefficientIntertwinersComp a ιj =
      ∑ j ∈ t.val.support, t.val j • u j := by
    apply Subtype.ext
    apply TensorProduct.ext'
    intro v w
    simp only [Submodule.coe_sum, LinearMap.sum_apply, Submodule.coe_smul, LinearMap.smul_apply,
      coefficientIntertwinersComp, LinearMap.comp_apply, u, tensorRightCoefficientIntertwiners_apply_tmul]
    change (heckeAct σG J J t v : V) ⊗ₜ w =
      ∑ j ∈ t.val.support, t.val j • ((σG (Quotient.out j) v.val) ⊗ₜ w)
    rw [heckeAct_apply σG J J t v, Finsupp.sum, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun _ _ => TensorProduct.smul_tmul' _ _ _
  let c := pair.cohomologyMap a q
  have hcomp : (leg).comp c =
      ∑ j ∈ t.val.support, t.val j • ((ρH (Quotient.out j)).comp leg) := by
    calc
      (leg).comp c = pair.cohomologyMap (coefficientIntertwinersComp a ιj) q :=
        (pair.cohomologyMap_comp a ιj q).symm
      _ = ∑ j ∈ t.val.support, t.val j • (pair.cohomologyMap (u j) q) := by
        rw [hcoeff]
        exact (map_sum (pair.cohomologyMapLinear q) _ _).trans
          (Finset.sum_congr rfl fun j _ => map_smul (pair.cohomologyMapLinear q) _ _)
      _ = _ := Finset.sum_congr rfl fun j _ =>
        congrArg (t.val j • ·) (pair.cohomologyMap_comp ιj (act(Quotient.out j)) q)
  have hconj : heckeAct ρH J J t = e.conj c := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := e.surjective x
    change heckeAct ρH J J t (e v) = e (c (e.symm (e v)))
    rw [e.symm_apply_apply]
    apply Subtype.ext
    rw [heckeAct_apply ρH J J t (e v)]
    change (t.val.sum fun j s => s • (ρH (Quotient.out j)) (leg v)) = leg (c v)
    simpa only [Finsupp.sum, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] using
      (LinearMap.congr_fun hcomp v).symm
  rw [hconj, LinearMap.trace_conj']

end Langlands.Shimura.LevelHecke
