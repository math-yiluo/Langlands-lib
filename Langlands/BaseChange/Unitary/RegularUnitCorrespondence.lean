import Langlands.BaseChange.Unitary.FrobeniusUnitaryComparison
import Langlands.BaseChange.Unitary.KottwitzUnitOrbitFormula
import Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching

/-! # The correspondence on the supported regular unitary classes -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura.KottwitzLocal Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary.UnramifiedUnitaryDatum

private theorem fixedCosets_nonempty_iff {G : Type*} [Group G]
    (θ : G →* G) (x : G) (K : Subgroup G) :
    Nonempty (twistedFixedCosets θ x K) ↔ ∃ z, twistedConj θ z x ∈ K := by
  constructor
  · rintro ⟨q⟩
    obtain ⟨z, _, hz⟩ := q.property
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨fixedCosetOfRep θ x K z hz⟩

section Transport

variable {G H : Type*} [Group G] [Group H] (e : G ≃* H) (θ : G →* G) (η : H →* H)
variable (he : ∀ z, e (θ z) = η (e z))

include he in
private theorem map_twistedConj (z x : G) : e (twistedConj θ z x) = twistedConj η (e z) (e x) := by
  simp only [twistedConj_apply, map_mul, map_inv, he]

include he in
private theorem fixedCosets_nonempty_map_iff (x : G) (K : Subgroup G) (J : Subgroup H)
    (hK : ∀ z, e z ∈ J ↔ z ∈ K) :
    Nonempty (twistedFixedCosets η (e x) J) ↔ Nonempty (twistedFixedCosets θ x K) := by
  rw [fixedCosets_nonempty_iff, fixedCosets_nonempty_iff]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := e.surjective z
    exact ⟨w, (hK _).mp ((map_twistedConj e θ η he w x) ▸ hz)⟩
  · rintro ⟨z, hz⟩
    exact ⟨e z, (map_twistedConj e θ η he z x) ▸ (hK _).mpr hz⟩

include he in
private theorem isTwistedConjugate_map_iff (x y : G) :
    IsTwistedConjugate ⊤ η (e x) (e y) ↔ IsTwistedConjugate ⊤ θ x y := by
  constructor
  · rintro ⟨z, _, hz⟩
    obtain ⟨w, rfl⟩ := e.surjective z
    exact ⟨w, Subgroup.mem_top _, e.injective ((map_twistedConj e θ η he w x).trans hz)⟩
  · rintro ⟨z, _, hz⟩
    exact ⟨e z, Subgroup.mem_top _, (map_twistedConj e θ η he z x).symm.trans (congrArg e hz)⟩

end Transport

variable {n : ℕ} (D : UnramifiedUnitaryDatum n) [LinearOrder D.W] (γ : D.G)

local notation "L" => D.frobeniusLevel
local notation "t" => D.frobeniusTwist
local notation "θG" => MonoidHom.id D.G
local notation "θH" => D.twist.toMonoidHom
local notation "θG'" => MonoidHom.id (KottwitzLevel.G L)
local notation "θH'" => MulEquiv.toMonoidHom (KottwitzLevel.theta L t)
local notation "eG" => ContinuousMulEquiv.toMulEquiv D.frobeniusGEquiv
local notation "eH" => ContinuousMulEquiv.toMulEquiv D.frobeniusHEquiv
local notation "Xs" => Set.ofPred (fun x : D.G => ∃ h : D.H, MulAut.conj h γ.val = Subtype.val x)
local notation "Ys" => Set.ofPred (fun δ : D.H => ∃ h : D.H, MulAut.conj h γ.val = D.norm δ)

set_option maxHeartbeats 800000 in
/-- The Kottwitz correspondence pairs the indices of representatives admitting a
conjugate in their respective levels. -/
theorem supportedRegularRepresentativesEquiv
    (rG : ConjugacyRepresentatives θG Xs) (rH : ConjugacyRepresentatives θH Ys) :
    ∃ e : {i : Fin rG.count // Nonempty (twistedFixedCosets θG (rG.rep i).val D.KG.subgroup)} ≃
        {j : Fin rH.count // Nonempty (twistedFixedCosets θH (rH.rep j).val D.KH.subgroup)},
      ∀ i, (L).corresponds t (eG (rG.rep i.val).val) (eH (rH.rep (e i).val).val) := by
  classical
  let I := {i : Fin rG.count // Nonempty (twistedFixedCosets θG (rG.rep i).val D.KG.subgroup)}
  let J := {j : Fin rH.count // Nonempty (twistedFixedCosets θH (rH.rep j).val D.KH.subgroup)}
  let R (x : D.G) (δ : D.H) := (L).corresponds t (eG x) (eH δ)
  have hG (x : D.G) : eG (θG x) = θG' (eG x) := rfl
  have hH (δ : D.H) : eH (θH δ) = θH' (eH δ) := D.frobeniusHEquiv_twist δ
  have hSG (x : D.G) : Nonempty ((L).ordinaryFixedCosets (eG x)) ↔
      Nonempty (twistedFixedCosets θG x D.KG.subgroup) :=
    fixedCosets_nonempty_map_iff eG θG θG' hG x _ _ D.frobeniusGEquiv_mem_level
  have hSH (δ : D.H) : Nonempty ((L).twistedCosets t (eH δ)) ↔
      Nonempty (twistedFixedCosets θH δ D.KH.subgroup) :=
    fixedCosets_nonempty_map_iff eH θH θH' hH δ _ _ D.frobeniusHEquiv_mem_level
  obtain ⟨hTransport, hRespect, hExists, _⟩ := kottwitzFixedPointCorrespondence L t
  have hSupport {x : D.G} {δ : D.H} (h : R x δ) :
      Nonempty (twistedFixedCosets θG x D.KG.subgroup) ↔
        Nonempty (twistedFixedCosets θH δ D.KH.subgroup) := by
    obtain ⟨c, hc⟩ := h
    obtain ⟨e, _, _, _, _⟩ := (hTransport (eG x) (eH δ) c hc).2
    exact (hSG x).symm.trans
      ((show Nonempty _ ↔ Nonempty _ from ⟨Nonempty.map e, Nonempty.map e.symm⟩).trans (hSH δ))
  have hForward (i : I) : ∃ j : J, R (rG.rep i.val).val (rH.rep j.val).val := by
    obtain ⟨δ', h⟩ := hExists.1 (eG (rG.rep i.val).val) ((hSG _).mpr i.property)
    obtain ⟨δ, rfl⟩ := (eH).surjective δ'
    have hδ : δ ∈ Ys := by
      obtain ⟨c, hc⟩ := h
      obtain ⟨q, hq⟩ := D.conjugate_of_correspondsThrough hc
      obtain ⟨p, hp⟩ := (rG.rep i.val).property
      refine ⟨q * p, ?_⟩
      rw [← hq, ← hp]
      simp only [MulAut.conj_apply]
      group
    obtain ⟨j, z, _, hz⟩ := rH.covers ⟨δ, hδ⟩
    change twistedConj θH z (rH.rep j).val = δ at hz
    have hj : R (rG.rep i.val).val (rH.rep j).val := by
      apply (hRespect.2.2.2 _ _ (eH z)).mp
      rw [← map_twistedConj eH θH θH' hH, hz]
      exact h
    exact ⟨⟨j, (hSupport hj).mp i.property⟩, hj⟩
  have hBackward (j : J) : ∃ i : I, R (rG.rep i.val).val (rH.rep j.val).val := by
    obtain ⟨x', h⟩ := hExists.2 (eH (rH.rep j.val).val) ((hSH _).mpr j.property)
    obtain ⟨x, rfl⟩ := (eG).surjective x'
    have hx : x ∈ Xs := by
      obtain ⟨c, hc⟩ := h
      obtain ⟨q, hq⟩ := D.conjugate_of_correspondsThrough hc
      obtain ⟨p, hp⟩ := (rH.rep j.val).property
      refine ⟨q⁻¹ * p, ?_⟩
      apply (MulAut.conj q).injective
      rw [hq, ← hp]
      simp only [MulAut.conj_apply]
      group
    obtain ⟨i, z, _, hz⟩ := rG.covers ⟨x, hx⟩
    change twistedConj θG z (rG.rep i).val = x at hz
    have hi : R (rG.rep i).val (rH.rep j.val).val := by
      apply (hRespect.2.2.1 _ _ (eG z)).mp
      rw [← map_twistedConj eG θG θG' hG, hz]
      exact h
    exact ⟨⟨i, (hSupport hi).mpr j.property⟩, hi⟩
  let f (i : I) : J := (hForward i).choose
  have hf (i : I) : R (rG.rep i.val).val (rH.rep (f i).val).val := (hForward i).choose_spec
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro i i' he
    apply Subtype.ext
    apply rG.distinct
    apply (isTwistedConjugate_map_iff eG θG θG' hG _ _).mp
    exact hRespect.2.1 _ _ _ (he ▸ hf i) (hf i')
  · intro j
    obtain ⟨i, hi⟩ := hBackward j
    refine ⟨i, Subtype.ext ?_⟩
    apply rH.distinct
    apply (isTwistedConjugate_map_iff eH θH θH' hH _ _).mp
    exact hRespect.1 _ _ _ (hf i) hi

end Langlands.BaseChange.Unitary.UnramifiedUnitaryDatum
