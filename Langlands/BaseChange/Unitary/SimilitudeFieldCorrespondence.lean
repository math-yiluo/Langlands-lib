import Langlands.BaseChange.Unitary.SimilitudeFieldOrbitalComparison
import Langlands.BaseChange.Unitary.RegularUnitCorrespondence

/-! # The correspondence on the supported regular similitude classes in the field case -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura.KottwitzLocal Langlands.TraceFormula
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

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

namespace KottwitzLevel

variable {A : Type*} [Group A] (L : KottwitzLevel A) (t : KottwitzTwist L.l)

/-- Transported to two groups `G` and `H` with a twisting endomorphism `θ` of `H`, Kottwitz's
correspondence pairs the indices of representatives of two families of classes, when it
preserves the two families, restricted to the representatives meeting the two levels. -/
theorem exists_supportedRepresentativesEquiv {G H : Type*} [Group G] [Group H]
    (eG : G ≃* L.G) (eH : H ≃* L.GE) (θ : H →* H)
    (hθ : ∀ z, eH (θ z) = L.thetaHom t (eH z)) (KG : Subgroup G) (KH : Subgroup H)
    (hKG : ∀ z, eG z ∈ L.K ↔ z ∈ KG) (hKH : ∀ z, eH z ∈ L.KE ↔ z ∈ KH) {X : Set G} {Y : Set H}
    (hXY : ∀ x δ, L.corresponds t (eG x) (eH δ) → x ∈ X → δ ∈ Y)
    (hYX : ∀ x δ, L.corresponds t (eG x) (eH δ) → δ ∈ Y → x ∈ X)
    (rG : ConjugacyRepresentatives (MonoidHom.id G) X) (rH : ConjugacyRepresentatives θ Y) :
    ∃ e : {i : Fin rG.count //
          Nonempty ↥(twistedFixedCosets (MonoidHom.id G) (rG.rep i).val KG)} ≃
        {j : Fin rH.count // Nonempty ↥(twistedFixedCosets θ (rH.rep j).val KH)},
      ∀ i : {i : Fin rG.count //
          Nonempty ↥(twistedFixedCosets (MonoidHom.id G) (rG.rep i).val KG)},
        L.corresponds t (eG (rG.rep i.val).val) (eH (rH.rep (e i).val).val) := by
  classical
  let I := {i : Fin rG.count //
    Nonempty ↥(twistedFixedCosets (MonoidHom.id G) (rG.rep i).val KG)}
  let J := {j : Fin rH.count // Nonempty ↥(twistedFixedCosets θ (rH.rep j).val KH)}
  let R (x : G) (δ : H) := L.corresponds t (eG x) (eH δ)
  let θE := (L.theta t).toMonoidHom
  have hG (x : G) : eG (MonoidHom.id G x) = MonoidHom.id L.G (eG x) := rfl
  have hH (δ : H) : eH (θ δ) = θE (eH δ) := hθ δ
  have hSG (x : G) : Nonempty (L.ordinaryFixedCosets (eG x)) ↔
      Nonempty (twistedFixedCosets (MonoidHom.id G) x KG) :=
    fixedCosets_nonempty_map_iff eG _ _ hG x _ _ hKG
  have hSH (δ : H) : Nonempty (L.twistedCosets t (eH δ)) ↔
      Nonempty (twistedFixedCosets θ δ KH) :=
    fixedCosets_nonempty_map_iff eH θ θE hH δ _ _ hKH
  obtain ⟨hTransport, hRespect, hExists, _⟩ := kottwitzFixedPointCorrespondence L t
  have hSupport {x : G} {δ : H} (h : R x δ) :
      Nonempty (twistedFixedCosets (MonoidHom.id G) x KG) ↔
        Nonempty (twistedFixedCosets θ δ KH) := by
    obtain ⟨c, hc⟩ := h
    obtain ⟨e, _, _, _, _⟩ := (hTransport (eG x) (eH δ) c hc).2
    exact (hSG x).symm.trans
      ((show Nonempty _ ↔ Nonempty _ from ⟨Nonempty.map e, Nonempty.map e.symm⟩).trans (hSH δ))
  have hForward (i : I) : ∃ j : J, R (rG.rep i.val).val (rH.rep j.val).val := by
    obtain ⟨δ', h⟩ := hExists.1 (eG (rG.rep i.val).val) ((hSG _).mpr i.property)
    obtain ⟨δ, rfl⟩ := eH.surjective δ'
    have hδ : δ ∈ Y := hXY _ _ h (rG.rep i.val).property
    obtain ⟨j, z, _, hz⟩ := rH.covers ⟨δ, hδ⟩
    change twistedConj θ z (rH.rep j).val = δ at hz
    have hj : R (rG.rep i.val).val (rH.rep j).val := by
      apply (hRespect.2.2.2 _ _ (eH z)).mp
      rw [← map_twistedConj eH θ θE hH, hz]
      exact h
    exact ⟨⟨j, (hSupport hj).mp i.property⟩, hj⟩
  have hBackward (j : J) : ∃ i : I, R (rG.rep i.val).val (rH.rep j.val).val := by
    obtain ⟨x', h⟩ := hExists.2 (eH (rH.rep j.val).val) ((hSH _).mpr j.property)
    obtain ⟨x, rfl⟩ := eG.surjective x'
    have hx : x ∈ X := hYX _ _ h (rH.rep j.val).property
    obtain ⟨i, z, _, hz⟩ := rG.covers ⟨x, hx⟩
    change twistedConj (MonoidHom.id G) z (rG.rep i).val = x at hz
    have hi : R (rG.rep i).val (rH.rep j.val).val := by
      apply (hRespect.2.2.1 _ _ (eG z)).mp
      rw [← map_twistedConj eG _ _ hG, hz]
      exact h
    exact ⟨⟨i, (hSupport hi).mpr j.property⟩, hi⟩
  let f (i : I) : J := (hForward i).choose
  have hf (i : I) : R (rG.rep i.val).val (rH.rep (f i).val).val := (hForward i).choose_spec
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro i i' he
    apply Subtype.ext
    apply rG.distinct
    apply (isTwistedConjugate_map_iff eG _ _ hG _ _).mp
    exact hRespect.2.1 _ _ _ (he ▸ hf i) (hf i')
  · intro j
    obtain ⟨i, hi⟩ := hBackward j
    refine ⟨i, Subtype.ext ?_⟩
    apply rH.distinct
    apply (isTwistedConjugate_map_iff eH θ θE hH _ _).mp
    exact hRespect.1 _ _ _ (hf i) hi

end KottwitzLevel

namespace UnramifiedSimilitudeDatum.FieldCompletedCoordinates

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {D : UnramifiedSimilitudeDatum F n}
  (P : D.FieldCompletedCoordinates)

variable [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]

private local instance : TopologicalSpace (FractionRing (Integers F)) := frobeniusCompletionTopology F
private local instance : ValuativeRel (FractionRing (Integers F)) := frobeniusCompletionValuativeRel F
private local instance : IsValuativeTopology (FractionRing (Integers F)) :=
  frobeniusCompletion_isValuativeTopology F

variable [NeZero n]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Kottwitz's correspondence pairs the indices of the representatives of the stable class of a
base similitude `γ` and of the twisted classes of norm `γ` that meet the respective hyperspecial
units. -/
theorem supportedRegularRepresentativesEquiv (γ : D.base.G)
    (rG : ConjugacyRepresentatives (MonoidHom.id D.base.G)
      {x : D.base.G | D.base.IsStablyConjugate γ x})
    (rH : ConjugacyRepresentatives D.action.toMonoidHom {δ : D.upper.G | D.IsNormOf γ δ}) :
    ∃ e : {i : Fin rG.count //
          Nonempty ↥(twistedFixedCosets (MonoidHom.id D.base.G) (rG.rep i).val
            D.base.K.subgroup)} ≃
        {j : Fin rH.count //
          Nonempty ↥(twistedFixedCosets D.action.toMonoidHom (rH.rep j).val D.upper.K.subgroup)},
      ∀ i : {i : Fin rG.count //
          Nonempty ↥(twistedFixedCosets (MonoidHom.id D.base.G) (rG.rep i).val
            D.base.K.subgroup)},
        P.level.corresponds P.twist (P.baseEquiv (rG.rep i.val).val)
        (P.upperEquiv (rH.rep (e.toFun i).val).val) :=
  KottwitzLevel.exists_supportedRepresentativesEquiv P.level P.twist P.baseEquiv.toMulEquiv
    P.upperEquiv.toMulEquiv
    D.action.toMonoidHom P.upperEquiv_actionHom _ _ P.baseEquiv_mem_level P.upperEquiv_mem_level
    (fun _ _ ⟨_, hc⟩ hx => D.isNormOf_of_isStablyConjugate hx (P.isNormOf_of_correspondsThrough hc))
    (fun _ _ ⟨_, hc⟩ hδ => D.isStablyConjugate_of_isNormOf hδ (P.isNormOf_of_correspondsThrough hc))
    rG rH

end UnramifiedSimilitudeDatum.FieldCompletedCoordinates

end Langlands.BaseChange.Unitary
