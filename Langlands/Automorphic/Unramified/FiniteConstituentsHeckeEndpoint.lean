import Langlands.Automorphic.Unramified.IsobaricFiniteLocalConstituents
import Langlands.Correspondence.CharacterSumConverse
import Langlands.Automorphic.Unramified.IsobaricHeckeRankOneRecovery
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof

/-! # Local constituent multisets at Hecke-family endpoints -/

noncomputable section

set_option autoImplicit false

universe uF uV uW

namespace Langlands.Automorphic.Unramified

open Langlands.Global

/-- Equal multisets of finite families give a reindexing matching their entries. -/
theorem exists_equiv_of_map_univ_val_eq {I J X : Type*} [Fintype I] [Fintype J]
  (a : I → X) (b : J → X) (h : Finset.univ.val.map a = Finset.univ.val.map b) :
  ∃ e : I ≃ J, ∀ i, a i = b (e i) := by
  classical
  obtain ⟨e, he⟩ := Langlands.LocalFactor.exists_equiv_of_map_univ_eq h
  exact ⟨e, fun i => (he i).symm⟩

variable {F : Type uF} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

local instance endpointRationalGroup (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance endpointContinuousGroup (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance endpointSmoothGroup (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance endpointFormsGroup (n : ℕ) : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance endpointLocalGroup {n : ℕ} {v : FinitePlace F} (A : LocalRealization F n v) :
    AddCommGroup A.Space := Submodule.addCommGroup _

private theorem rankOne_localFactor_apply (v : FinitePlace F)
    (χ : HeckeCharacter F) (g : FiniteLocalGL F 1 v) (z : ULift.{uF} ℂ) :
    ((RankOneHecke.presentation.{uF, uF} χ).localFactor v).representation g z =
      (χ.finiteComponent v (Matrix.GeneralLinearGroup.det g) : ℂ) • z := by
  change (χ.finiteLocalDeterminant 1 v g : ℂ) • z = _
  rw [HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det]

set_option maxHeartbeats 1000000 in
private theorem finiteComponent_eq_of_rankOne_localFactor_equiv (v : FinitePlace F)
    {χ ξ : HeckeCharacter F}
    (E : ((RankOneHecke.presentation.{uF, uF} χ).localFactor v).representation.Equiv
      ((RankOneHecke.presentation.{uF, uF} ξ).localFactor v).representation) :
    χ.finiteComponent v = ξ.finiteComponent v := by
  apply DFunLike.ext
  intro a
  apply Units.ext
  let g : FiniteLocalGL F 1 v := Matrix.GeneralLinearGroup.scalar (Fin 1) a
  have hg : Matrix.GeneralLinearGroup.det g = a := by
    simp [g, Matrix.GeneralLinearGroup.det_scalar]
  let x : ULift.{uF} ℂ := ⟨1⟩
  have hx : x ≠ 0 := fun hzero => one_ne_zero (congrArg ULift.down hzero)
  let e : ULift.{uF} ℂ ≃ₗ[ℂ] ULift.{uF} ℂ := E.toLinearEquiv
  have hl := congrArg (fun z : ULift.{uF} ℂ => e z) (rankOne_localFactor_apply v χ g x)
  have hr := rankOne_localFactor_apply v ξ g (e x)
  have he := hl.symm.trans ((LinearMap.congr_fun (E.isIntertwining' g) x).trans hr)
  rw [hg, map_smul] at he
  exact smul_left_injective ℂ ((map_ne_zero_iff e e.injective).mpr hx) he

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem finiteComponent_eq_of_rankOne_localClass_eq (v : FinitePlace F)
    {χ ξ : HeckeCharacter F}
    (h : (RankOneHecke.cuspidal χ).isoClass.finiteLocalClass v =
      (RankOneHecke.cuspidal ξ).isoClass.finiteLocalClass v) :
    χ.finiteComponent v = ξ.finiteComponent v := by
  let P := RankOneHecke.presentation.{uF, uF} χ
  let Q := RankOneHecke.presentation.{uF, uF} ξ
  obtain ⟨hP, _, _⟩ := RankOneHecke.presentation_localComponent_isSupercuspidal.{uF, uF} χ v
  obtain ⟨hQ, _, _⟩ := RankOneHecke.presentation_localComponent_isSupercuspidal.{uF, uF} ξ v
  have hp := CuspidalOperatorRealization.finiteLocalClass_isoClass (RankOneHecke.cuspidal χ) P v hP
  have hq := CuspidalOperatorRealization.finiteLocalClass_isoClass (RankOneHecke.cuspidal ξ) Q v hQ
  have hcls : (P.localComponent v).isoClass = (Q.localComponent v).isoClass :=
    hp.symm.trans (h.trans hq)
  obtain ⟨e⟩ := ((P.localComponent v).isoClass_eq_iff _).mp hcls
  let p := P.presentation.localComponentEquiv P.finiteSlice.nonzero v
  let q := Q.presentation.localComponentEquiv Q.finiteSlice.nonzero v
  exact finiteComponent_eq_of_rankOne_localFactor_equiv v (χ := χ) (ξ := ξ) (p.trans (e.trans q.symm))

/-- A Hecke-family endpoint consists of its rank-one cuspidal realizations. -/
theorem isobaricData_eq_of_heckeFamily {n : ℕ} {D : IsobaricData F}
    {μ : Fin n → HeckeCharacter F} (h : D.HasHeckeFamily.{uF, uV} μ) :
    D = Finset.univ.val.map (fun i => RankOneHecke.cuspidalClass (μ i)) := by
  obtain ⟨k, a, ha, s, hs, hEuler⟩ := h.exists_sameEulerPolynomials_rankOne
  obtain ⟨e, he⟩ := cuspidalSpectralRigidity.{uF, uV}.2.2 F k n a
    (fun i => RankOneHecke.cuspidalClass (μ i)) s
    (fun i => RankOneHecke.cuspidalSystem.{uF, uV} (μ i)) hs
    (fun i => RankOneHecke.cuspidalClass_hasSpectralSystem.{uF, uV} (μ i)) hEuler
  rw [← ha]
  simp only [show a = (fun i => RankOneHecke.cuspidalClass (μ i)) ∘ e from funext he,
    ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Equality of local constituent multisets at two Hecke-family endpoints
gives equality, up to reindexing, of the actual local characters. -/
theorem sameFiniteComponentsAt_of_localConstituentsAt_eq {n : ℕ}
    {D D' : IsobaricData F} {μ μ' : Fin n → HeckeCharacter F}
    (h : D.HasHeckeFamily.{uF, uV} μ) (h' : D'.HasHeckeFamily.{uF, uW} μ')
    (v : FinitePlace F) (he : D.localConstituentsAt v = D'.localConstituentsAt v) :
    HeckeFamily.SameFiniteComponentsAt μ μ' v := by
  rw [isobaricData_eq_of_heckeFamily h, isobaricData_eq_of_heckeFamily h'] at he
  simp only [IsobaricData.localConstituentsAt, Multiset.map_map, Function.comp_apply] at he
  obtain ⟨e, hmatch⟩ := exists_equiv_of_map_univ_val_eq _ _ he
  refine ⟨e, fun i => finiteComponent_eq_of_rankOne_localClass_eq v ?_⟩
  exact eq_of_heq (Sigma.mk.inj_iff.mp (hmatch i)).2

end Langlands.Automorphic.Unramified
