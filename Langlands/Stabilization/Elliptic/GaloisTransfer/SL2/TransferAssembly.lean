import Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.NeutralTransfer
import Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TransferCoefficient

/-! # Assembly of the transfer index of `SL₂` -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer.SL2

open _root_.Langlands.Stabilization.Elliptic.SL2
  hiding NeutralTransfer TorusTransfer TransferIndex TransferStatement

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {p : ∀ E : Quadratics F, Presentation E}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- No triple carries both the neutral transfer and a torus transfer: the unit and a
nontrivial Kottwitz element cannot be attached to the same class. -/
theorem neutral_torus_false {I : TraceIndex p} {e : EllipticTrace F ≃ StrongClass F (group F)}
    {M : DualModel F (group F) L} {B : GaloisEllipticTriple F L} {E : Quadratics F}
    (N : NeutralTransfer e M B) (T : TorusTransfer I e M B E) : False := by
  obtain ⟨z⟩ := TransferCoefficient.nonempty_regularPoints (p E).nonsquare
  obtain ⟨t, ht⟩ := N.classes.surjective (T.classes z)
  have h1 : ComesFrom M B (N.classes t) ⟨e t, 1⟩ := (N.pair t _).mpr ⟨rfl, rfl⟩
  rw [ht] at h1
  exact ((T.pair z _).mp h1).2 rfl

/-- A triple carries torus transfers for at most one quadratic extension. -/
theorem torus_torus_eq (hS : StrongIndexStatement) {I : TraceIndex p}
    {e : EllipticTrace F ≃ StrongClass F (group F)} (he : ∀ t, (e t).geometric = I.cl t)
    {M : DualModel F (group F) L} {B : GaloisEllipticTriple F L} {E E' : Quadratics F}
    (T : TorusTransfer I e M B E) (T' : TorusTransfer I e M B E') : E = E' := by
  obtain ⟨z⟩ := TransferCoefficient.nonempty_regularPoints (p E).nonsquare
  obtain ⟨z', hz'⟩ := T'.classes.surjective (T.classes z)
  obtain ⟨κ, hκ⟩ := exists_kottwitz_ne_one hS I (e (I.tr ⟨E, z⟩)).rep
    ⟨I.tr ⟨E, z⟩, by rw [StrongClass.rep_stable, he]⟩
  have h1 : ComesFrom M B (T.classes z) ⟨e (I.tr ⟨E, z⟩), κ⟩ := (T.pair z _).mpr ⟨rfl, hκ⟩
  rw [← hz'] at h1
  have h2 := e.injective ((T'.pair z' _).mp h1).1
  obtain ⟨w, -, -, hfib⟩ := I.fibre E z
  rcases (hfib ⟨E', z'⟩).mp h2.symm with h | h
  · exact (congrArg Sigma.fst h).symm
  · exact (congrArg Sigma.fst h).symm

/-- The transfer index of a section, from the neutral transfer and from torus transfers on
every triple equivalent to a fixed triple, one for each quadratic extension. -/
theorem nonempty_transferIndex_of (hS : StrongIndexStatement) (hT : RegularTransferStatement)
    (hC : EndoscopicPairCorrespondenceStatement) (I : TraceIndex p)
    (e : EllipticTrace F ≃ StrongClass F (group F)) (he : ∀ t, (e t).geometric = I.cl t)
    (M : DualModel F (group F) L) (R : TripleSection F L)
    (hTor : ∀ E : Quadratics F, ∃ A : GaloisEllipticTriple F L, ∀ B : GaloisEllipticTriple F L,
      A.Equivalent B → Nonempty (TorusTransfer I e M B E)) :
    Nonempty (TransferIndex I e M R) := by
  have hq : IsQuasiSplit (group F) := isQuasiSplit_group
  have hsc := simplyConnected_of_strongIndex hS I
  obtain ⟨i₀, hi₀, -⟩ := R.unique (principalTriple M hq)
  obtain ⟨φ, x, hR⟩ := hi₀
  have hTT : ∀ E, ∃ i : R.reps, Nonempty (TorusTransfer I e M i.val E) := fun E => by
    obtain ⟨A, hA⟩ := hTor E
    obtain ⟨i, hi, -⟩ := R.unique A
    exact ⟨i, hA _ hi⟩
  choose iT hiT using hTT
  let N : NeutralTransfer e M i₀.val := neutralTransfer hS hT hC I e he M φ hR
  let index : Option (Quadratics F) → R.reps := fun o => o.elim i₀ iT
  have hinj : Function.Injective index := by
    intro o o' h
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some E' =>
        exact (neutral_torus_false N ((show iT E' = i₀ from h.symm) ▸ (hiT E').some)).elim
    | some E =>
      cases o' with
      | none =>
        exact (neutral_torus_false N ((show iT E = i₀ from h) ▸ (hiT E).some)).elim
      | some E' =>
        have h' : iT E = iT E' := h
        exact congrArg some (torus_torus_eq hS he (hiT E).some (h' ▸ (hiT E').some))
  refine ⟨{
    index := ⟨index, hinj⟩
    active := fun i => ⟨?_, ?_⟩
    neutral := N
    torus := fun E => (hiT E).some }⟩
  · rintro ⟨w⟩
    obtain ⟨⟨s, κ⟩, hw, -⟩ := hT M hq hsc i.val w
    by_cases hκ : κ = 1
    · subst hκ
      have hP := comesFrom_principal M hq s
      obtain ⟨u, hu, -⟩ := ((hC M hq hsc ⟨s, 1⟩ _ _ hP).1 i.val w).1.mp hw
      refine ⟨none, ?_⟩
      exact (R.unique (principalTriple M hq)).unique ⟨φ, x, hR⟩ ⟨u, hu⟩
    · obtain ⟨⟨E, z⟩, hz⟩ := exists_tr I (e.symm s)
      let T := (hiT E).some
      have hTz : ComesFrom M (iT E).val (T.classes z) ⟨s, κ⟩ :=
        (T.pair z _).mpr ⟨by rw [hz, e.apply_symm_apply], hκ⟩
      obtain ⟨u, hu, -⟩ := ((hC M hq hsc ⟨s, κ⟩ _ _ hTz).1 i.val w).1.mp hw
      refine ⟨some E, ?_⟩
      exact (R.unique (iT E).val).unique (iT E).val.equivalent_refl ⟨u, hu⟩
  · rintro ⟨o, rfl⟩
    cases o with
    | none =>
      obtain ⟨t⟩ := TransferCoefficient.nonempty_ellipticTrace (F := F)
      exact ⟨N.classes t⟩
    | some E =>
      obtain ⟨z⟩ := TransferCoefficient.nonempty_regularPoints (p E).nonsquare
      exact ⟨(hiT E).some.classes z⟩

end Langlands.Stabilization.Elliptic.GaloisTransfer.SL2
