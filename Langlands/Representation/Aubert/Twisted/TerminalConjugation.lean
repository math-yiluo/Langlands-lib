import Langlands.Representation.Aubert.Twisted.TerminalTwist

/-! # Signed conjugation on the connected terminal functor -/

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Aubert.Twisted.IndexTwo.TerminalData
open CategoryTheory
universe i g r

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [Fintype ι] [LinearOrder ι]
    {D : IndexTwo H} (C : D.TerminalData ι) (k : ℕ)

local notation "τ" => SmoothRep.pullbackFunctor C.action.θ

omit [Fintype ι] in
private theorem back (A : SmoothRep.{0,g,max g r} ℂ H) (h : H) (x : A) :
    A.representation h x = ((τ).obj A).representation (C.action.θ h) x := by
  change A.representation h x = A.representation (C.action.θ (C.action.θ h)) x
  rw [theta_theta D C.action C.conj]

/-- Apply the signed permutation of the removed roots with the identity
on coefficient vectors, first from the conjugate and then in reverse. -/
def conjugationEquiv (A : SmoothRep.{0,g,max g r} ℂ H) :
    ((C.connected.{i,g,r} k).obj ((τ).obj A)).representation.Equiv
      ((τ).obj ((C.connected.{i,g,r} k).obj A)).representation :=
  let T : (τ).obj A →ₗ[ℂ] A := LinearMap.id
  let S : A →ₗ[ℂ] (τ).obj A := LinearMap.id
  let U := terminalTwist C.dec C.closed C.unimod C.anti C.mono C.action
    ((τ).obj A) A T (fun _ _ => rfl) k
  let V := terminalTwist C.dec C.closed C.unimod C.anti C.mono C.action
    A ((τ).obj A) S (C.back A) k
  Representation.Equiv.mk {
    toLinearMap := U
    invFun := V
    left_inv := terminalTwist_terminalTwist C.dec C.closed C.unimod C.anti C.mono C.action
      ((τ).obj A) A T (fun _ _ => rfl) S (C.back A) (theta_theta D C.action C.conj)
      C.square (fun _ => rfl) k
    right_inv := terminalTwist_terminalTwist C.dec C.closed C.unimod C.anti C.mono C.action
      A ((τ).obj A) S (C.back A) T (fun _ _ => rfl) (theta_theta D C.action C.conj)
      C.square (fun _ => rfl) k }
    (fun h => LinearMap.ext (terminalTwist_representation C.dec C.closed C.unimod
      C.anti C.mono C.action ((τ).obj A) A T (fun _ _ => rfl) k h))

/-- Conjugation by the outside involution commutes with the connected
terminal functor, with the signs from the ordered roots. -/
def conjugationIso :
    (τ) ⋙ C.connected.{i,g,r} k ≅ C.connected.{i,g,r} k ⋙ (τ) :=
  NatIso.ofComponents (fun A => SmoothRep.mkIso (C.conjugationEquiv.{i,g,r} k A))
    (fun {A B} f => by
      apply ObjectProperty.hom_ext
      apply Rep.hom_ext
      apply DFunLike.ext
      intro x
      exact (terminalMap_terminalTwist C.dec C.closed C.unimod C.anti C.mono C.action
        ((τ).obj A) A LinearMap.id (fun _ _ => rfl) (A' := (τ).obj B) (B' := B)
        LinearMap.id (fun _ _ => rfl) ((τ).map f) f (fun _ => rfl) k x).symm)

/-- The outside operator of the coefficient as a map to its conjugate. -/
def toConjugate (A : SmoothRep.{0,g,max g r} ℂ G) :
    SmoothRep.restrictSubgroup H A ⟶ (τ).obj (SmoothRep.restrictSubgroup H A) :=
  SmoothRep.ofHom ⟨A.representation D.ε, fun h => LinearMap.ext (C.component A h)⟩

/-- Recover precisely the original full action from the conjugation comparison. -/
theorem conjugationIso_component (A : SmoothRep.{0,g,max g r} ℂ G)
    (x : (C.connected.{i,g,r} k).obj (SmoothRep.restrictSubgroup H A)) :
    SmoothRep.hom ((C.connected.{i,g,r} k).map (C.toConjugate A) ≫
      (C.conjugationIso.{i,g,r} k).hom.app (SmoothRep.restrictSubgroup H A)) x =
        C.outside k A x := by
  let B := SmoothRep.restrictSubgroup H A
  have p := terminalMap_terminalTwist C.dec C.closed C.unimod C.anti C.mono C.action
    B B (A.representation D.ε) (C.component A) (A' := (τ).obj B) (B' := B)
    LinearMap.id (fun _ _ => rfl) (C.toConjugate A) (𝟙 B) (fun _ => rfl) k x
  have q := congrArg (fun f : (C.connected.{i,g,r} k).obj B ⟶ (C.connected.{i,g,r} k).obj B =>
    SmoothRep.hom f (C.outside k A x)) ((C.connected.{i,g,r} k).map_id B)
  exact p.symm.trans q

end Langlands.Aubert.Twisted.IndexTwo.TerminalData
