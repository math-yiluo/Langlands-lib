import Langlands.Endoscopy.Classification.ActsOfALIRStatement
import Langlands.Endoscopy.Classification.LocalIntertwiningProof
import Langlands.Endoscopy.Classification.SummandTrace
import Langlands.Endoscopy.Packet.ScalarExpansionProof
import Langlands.Representation.Smooth.Schur.Proof

/-! # Recovering the intertwining action from the packet identity -/

namespace Langlands.Endoscopy.Classification
open Packet ScalarComparison

universe u v w i g r o a h

namespace Summands

variable {L : LocalGroup.{g}} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ L.X V} {J : Type*} [Fintype J] {q : J → LocalGroup.Irr.{g,r} L}
    (S : Summands ρ (fun j => (L.model (q j)).representation))

private theorem zero_of_ne {b c : LocalGroup.Irr.{g,r} L} (h : b ≠ c)
    (f : (L.model b).representation.IntertwiningMap (L.model c).representation) : f = 0 := by
  have : (L.model b).representation.IsIrreducible := b.val.exists_eq.choose_spec.choose
  have : (L.model c).representation.IsIrreducible := c.val.exists_eq.choose_spec.choose
  apply (Representation.IsIrreducible.bijective_or_eq_zero f).resolve_left
  intro hf
  apply h
  apply Subtype.ext
  exact b.val.exists_eq.choose_spec.choose_spec.symm.trans
    ((SmoothRep.irreducibleIsoClass_eq_of_equiv _ _ (f.ofBijective hf)).trans
      c.val.exists_eq.choose_spec.choose_spec)

/-- In a multiplicity-free decomposition every map from a constituent is
proportional to its inclusion. -/
theorem eq_smul_inc (hq : Function.Injective q) (j : J)
    (ι : (L.model (q j)).representation.IntertwiningMap ρ) :
    ∃ d : ℂ, ∀ y, ι y = d • S.inc j y := by
  classical
  let τ := (L.model (q j)).representation
  obtain ⟨d, hd, _⟩ := admissibleSchur_scalarEndomorphism τ (q j).property
    (q j).val.exists_eq.choose_spec.choose ((S.proj j).comp ι)
  refine ⟨d, fun y => ?_⟩
  rw [← S.total (ι y), Fintype.sum_eq_single j]
  · have h : S.proj j (ι y) = d • y := congrArg (fun f : τ.IntertwiningMap τ => f y) hd
    rw [h, map_smul]
  · intro k hk
    have h := zero_of_ne (hq.ne hk.symm) ((S.proj k).comp ι)
    have hz : S.proj k (ι y) = 0 := congrArg (fun f : τ.IntertwiningMap
      (L.model (q k)).representation => f y) h
    rw [hz, map_zero]

include S in
/-- A finite-order intertwiner has one unit scalar per constituent,
independent of the choice of intertwining map. -/
theorem exists_unit_scalar (hq : Function.Injective q) (T : ρ.IntertwiningMap ρ)
    (hT : ∃ n : ℕ, 0 < n ∧ T.toLinearMap ^ n = 1) (j : J) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ ι : (L.model (q j)).representation.IntertwiningMap ρ,
      ∀ y, T (ι y) = d • ι y := by
  obtain ⟨d, hd⟩ := S.eq_smul_inc hq j (T.comp (S.inc j))
  change ∀ y, T (S.inc j y) = d • S.inc j y at hd
  refine ⟨d, ?_, ?_⟩
  · obtain ⟨n, hn, hpow⟩ := hT
    let τ := (L.model (q j)).representation
    have : τ.IsIrreducible := (q j).val.exists_eq.choose_spec.choose
    have : Nontrivial (L.model (q j)) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.X) τ.asModule
    obtain ⟨y, hy⟩ := exists_ne (0 : L.model (q j))
    have hv : S.inc j y ≠ 0 := fun he => hy (by rw [← S.retract j y, he, map_zero])
    have hp (m : ℕ) : (T.toLinearMap ^ m) (S.inc j y) = d ^ m • S.inc j y := by
      induction m with
      | zero => rw [pow_zero, pow_zero, one_smul]; rfl
      | succ m ih =>
        rw [pow_succ, Module.End.mul_apply, show T.toLinearMap (S.inc j y) = _ from hd y,
          map_smul, ih, smul_smul, pow_succ']
    apply Complex.norm_eq_one_of_pow_eq_one _ hn.ne'
    apply smul_left_injective ℂ hv
    change d ^ n • S.inc j y = (1 : ℂ) • S.inc j y
    rw [← hp, hpow, one_smul]
    rfl
  · intro ι y
    obtain ⟨b, hb⟩ := S.eq_smul_inc hq j ι
    rw [hb, map_smul, hd, smul_comm]

end Summands

namespace PacketTable.Transfers.Operators

private theorem finite_power {H : Type h} [Group H] [Finite H] {M : Type*} [Monoid M]
    (A : H →* M) (z : H) {T : M} (eq : T = A z) : ∃ n : ℕ, 0 < n ∧ T ^ n = 1 := by
  refine ⟨orderOf z, orderOf_pos _, ?_⟩
  rw [eq, ← map_pow, pow_orderOf_eq_one, map_one]

set_option maxHeartbeats 800000 in
theorem finiteActionOrder : FiniteActionOrderStatement.{u,v,w,i,g,r,o,a,h} := by
  intro W _ _ K B D R x p H _ _ word ha z c
  obtain ⟨A, hA⟩ := ha c
  exact finite_power A (word z) (hA z)

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (N : p.Counts)

set_option maxHeartbeats 800000 in
/-- Choose the same weight on all copies of each inducing class and summand.
Values outside the residual support do not enter any occurrence sum. -/
private theorem choose_weights (S : R.Splitting p N) (hm : N.MultiplicityFree) (z : p.Word)
    (ho : ∀ c : p.Class, ∃ n : ℕ, 0 < n ∧ (R.selfMap p z c).toLinearMap ^ n = 1) :
    ∃ d : ∀ b, N.Summand b → ℂ, (∀ j, ‖N.weight d j‖ = 1) ∧
      ∀ (j : N.Occ), let c := (B.packet p.residual).toSupport j.1
      ∀ ι : ((B.group x).model (N.label c.val j.2)).representation.IntertwiningMap (R.ind p c),
        ∀ y, R.selfMap p z c (ι y) = N.weight d j • ι y := by
  classical
  choose a ha using fun (c : p.Class) (b : N.Summand c.val) =>
    (S c).exists_unit_scalar (hm c.val c.property) (R.selfMap p z c) (ho c) b
  let d : ∀ b, N.Summand b → ℂ := fun b =>
    if h : b ∈ (B.packet p.residual).Support then a ⟨b, h⟩ else fun _ => 0
  have hd (j : N.Occ) : N.weight d j = a ((B.packet p.residual).toSupport j.1) j.2 := by
    unfold Packet.InductionData.weight d
    rw [dite_eq_left (show (B.packet p.residual).label j.1 ∈ (B.packet p.residual).Support from
      ⟨j.1, rfl⟩)]
    rfl
  refine ⟨d, fun j => ?_, fun j => ?_⟩
  · exact (congrArg norm (hd j)).trans (ha _ _).1
  · intro c ι y
    exact ((ha c j.2).2 ι y).trans (congrArg (fun b : ℂ => b • ι y) (hd j).symm)

private theorem expansion_apply {I S F : Type*} [Fintype I] (Θ : S → F → ℂ)
    (q : I → S) (d : I → ℂ) (f : F) :
    expansion 1 Θ q d f = ∑ j, d j * Θ (q j) f := by
  simp only [expansion, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, one_mul]

private theorem expansion_sigma {I S F : Type*} [Fintype I]
    {J : I → Type*} [∀ i, Fintype (J i)] (Θ : S → F → ℂ)
    (q : (Σ i, J i) → S) (d : (Σ i, J i) → ℂ) (f : F) :
    expansion 1 Θ q d f = ∑ i, ∑ j, d ⟨i, j⟩ * Θ (q ⟨i, j⟩) f :=
  (expansion_apply Θ q d f).trans (Fintype.sum_sigma _)

set_option maxHeartbeats 800000 in
/-- The operator sum on full tests grouped by target class, with one copy
of the scalar for each occurrence of that class. -/
theorem traceSum_scalarExpansion (S : R.Splitting p N) (hm : N.MultiplicityFree)
    (hd : N.Disjoint) (z : p.Word) (d : ∀ b, N.Summand b → ℂ)
    (h : ∀ (j : N.Occ), let c := (B.packet p.residual).toSupport j.1
      ∀ y, R.selfMap p z c ((S c).inc j.2 y) = N.weight d j • (S c).inc j.2 y) :
    R.traceSum p z = ∑ s : (B.packet x).Support,
      (((B.packet x).multiplicity s.val : ℂ) * N.scalar d s) • B.S.theta (B.P x).group s.val := by
  let Θ := fun s : (B.packet x).Support => B.S.theta (B.P x).group s.val
  refine Eq.trans (b := expansion 1 Θ N.constituent (N.weight d)) ?_ ?_
  · funext f
    refine Eq.trans ?_ (expansion_sigma Θ N.constituent (N.weight d) f).symm
    unfold traceSum
    refine Finset.sum_congr rfl fun j _ => ?_
    let c := (B.packet p.residual).toSupport j
    have ht := Summands.trace_scalar (B.group x) (S c) (R.adm p c)
      (fun b => (N.label c.val b).property) (R.selfMap p z c).toLinearMap
      (d c.val) (fun b => h ⟨j, b⟩) f
    exact ht
  · exact (Packet.Induction.scalarExpansion N hm hd 1 Θ d).trans (one_smul ℂ _)

/-- Recover all occurrence signs from the expansion grouped by class. -/
private theorem sign_eq_weight {M G A E Test : Type*} [AddCommGroup A] [AddCommGroup E]
    {L : PairedPacket M A} {P : PairedPacket G E} (N : InductionData L P)
    (hm : N.MultiplicityFree) (hd : N.Disjoint) (Θ : P.Support → Test → ℂ)
    (hi : LinearIndependent ℂ Θ) (e : P.Occ → ℂ) (he : ∀ i, e i = 1 ∨ e i = -1)
    (d : ∀ b, N.Summand b → ℂ) (hu : ∀ j, ‖N.weight d j‖ = 1)
    (ht : expansion 1 Θ P.toSupport e = ∑ s : P.Support,
      ((P.multiplicity s.val : ℂ) * N.scalar d s) • Θ s) (j : N.Occ) :
    e (N.matchOcc j) = N.weight d j := by
  obtain ⟨_, _, hc, hw⟩ := Packet.Induction.counting N hm hd
  have hs := Packet.Induction.scalarExpansion N hm hd 1 Θ d
  rw [one_smul, hw d] at hs
  have h := (scalarComparison 1 one_ne_zero Θ hi P.toSupport N.constituent hc
    e he (N.scalar d) (fun _ => hu _)).mp (ht.trans hs.symm) (N.matchOcc j)
  rw [show P.toSupport (N.matchOcc j) = N.constituent j from Subtype.ext (N.preserves j)] at h
  exact h.trans (congrFun (hw d) j).symm

set_option maxHeartbeats 800000 in
/-- The implication of AGIKMS Lemma 1.10.2 from the packet identity to
scalar action for a single presentation. -/
theorem actsOfALIR : ActsOfALIRStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D R x p N hr hm hd hp hi hE hA ho z
  obtain ⟨S⟩ := hr.1
  obtain ⟨d, hu, ha⟩ := R.choose_weights p N S hm z (ho z)
  let Θ := fun s : (B.packet x).Support => B.S.theta (B.P x).group s.val
  let e := fun i => B.sign x i (p.component z)
  have hΘ : LinearIndependent ℂ Θ := LinearIndependent.comp hi _ Subtype.val_injective
  have htr : expansion 1 Θ (B.packet x).toSupport e = R.traceSum p z := by
    funext f
    exact (expansion_apply Θ _ e f).trans (((localIntertwining R x hE).2.mp hA).2 p z f)
  have hg := htr.trans (R.traceSum_scalarExpansion p N S hm hd z d
    (fun j => ha j ((S ((B.packet p.residual).toSupport j.1)).inc j.2)))
  intro j c ι y
  have hs := sign_eq_weight N hm hd Θ hΘ e (fun i => hp.2 i (p.component z)) d hu hg j
  exact (ha j ι y).trans (congrArg (fun b : ℂ => b • ι y) hs.symm)

end PacketTable.Transfers.Operators
end Langlands.Endoscopy.Classification
