import Langlands.Representation.Aubert.Twisted.DirectMate
import Langlands.Representation.Aubert.Twisted.FrobeniusTransport

/-! # Signed induction comparison by the direct mate on terminal quotients -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
open CategoryTheory
universe uI uG uV

namespace Langlands.Aubert.Twisted
open General General.FaceStage

variable {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  {θ : G ≃ₜ* G}

/-- Passing to inverse comparison maps inverts the scalar in a transport square. -/
theorem Transport.inv_square {X X' Y Y' : SmoothRep.{0,uG,uV} ℂ G}
    (S : Transport θ X X') (T : Transport θ Y Y') (e : X ≅ Y) (e' : X' ≅ Y')
    (z w : ℂ) (hw : w * z = 1)
    (h : ∀ x, T.lin (SmoothRep.hom e.hom x) = z • SmoothRep.hom e'.hom (S.lin x)) (y : Y) :
    S.lin (SmoothRep.hom e.inv y) = w • SmoothRep.hom e'.inv (T.lin y) := by
  have he := congrArg (fun f => SmoothRep.hom f y) e.inv_hom_id
  change SmoothRep.hom e.hom (SmoothRep.hom e.inv y) = y at he
  have he' := congrArg (fun f => SmoothRep.hom f (S.lin (SmoothRep.hom e.inv y))) e'.hom_inv_id
  change SmoothRep.hom e'.inv (SmoothRep.hom e'.hom (S.lin (SmoothRep.hom e.inv y))) = _ at he'
  have a := h (SmoothRep.hom e.inv y)
  rw [he] at a
  rw [a, map_smul, smul_smul, hw, one_smul]
  exact he'.symm

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace B] [NonarchimedeanGroup B]
  {ι : Type uI} [Fintype ι] [LinearOrder ι] (C : Complex.ParabolicFamily ι B)
  (F : FamilyTwist C.P C.M C.U) (k : ℕ)

/-- A commuting square induces a commuting square on the terminal quotients. -/
theorem Transport.onTerminal_square {A A' B₁ B₁' : SmoothRep.{0,uG,max uI uG uV} ℂ B}
    (S : Transport F.θ A A') (T : Transport F.θ B₁ B₁') (f : A ⟶ B₁) (g : A' ⟶ B₁')
    (h : ∀ x, T.lin (SmoothRep.hom f x) = SmoothRep.hom g (S.lin x))
    (y : (terminal.{uI,uG,uV} C k).obj A) :
    (Transport.onTerminal.{uI,uG,uV} C F T k).lin
        (SmoothRep.hom ((terminal.{uI,uG,uV} C k).map f) y) =
      SmoothRep.hom ((terminal.{uI,uG,uV} C k).map g)
        ((Transport.onTerminal.{uI,uG,uV} C F S k).lin y) :=
  (terminalMap_terminalTwist.{uI,uG,max uI uV} C.dec C.closed C.unimod C.anti C.mono
    F A A' S.lin S.comm T.lin T.comm f g (fun x => (h x).symm) k y).symm

variable {P Q M U N : Subgroup G} (b : B ≃ₜ* M)
  (p : IsSemidirectDecomposition P M U) (hu : IsClosed (U : Set G))
  (hU : IsUnimodularModulus U hu)
  (q : IsSemidirectDecomposition Q M N) (hn : IsClosed (N : Set G))
  (hN : IsUnimodularModulus N hn)
  {A A' : SmoothRep.{0,uG,max uI uG uV} ℂ B} {X X' : SmoothRep.{0,uG,max uI uG uV} ℂ G}

/-- The mate from an ambient object to standard induction of the terminal
quotient, using a comparison on opposite induction of the coefficient. -/
def terminalMate (A : SmoothRep.{0,uG,max uI uG uV} ℂ B)
    (e : (terminal.{uI,uG,uV} C k).obj ((coarseJacquet q hn b).obj
      ((coarseInduction.{uG,max uI uV} q hn b).obj A)) ≅ (coarseJacquet p hu b).obj X) :
    X ⟶ (coarseInduction.{uG,max uI uV} p hu b).obj ((terminal.{uI,uG,uV} C k).obj A) :=
  directMate (coarseAdjunction.{uG,max uI uV} p hu b hU)
    (coarseAdjunction.{uG,max uI uV} q hn b hN) (terminal.{uI,uG,uV} C k) A e.inv

variable (R : LeviCompatibility P U b θ F.θ) (L : LeviCompatibility Q N b θ F.θ)
  (S : Transport F.θ A A') (T : Transport θ X X')
  (e : (terminal.{uI,uG,uV} C k).obj ((coarseJacquet q hn b).obj
    ((coarseInduction.{uG,max uI uV} q hn b).obj A)) ≅ (coarseJacquet p hu b).obj X)
  (e' : (terminal.{uI,uG,uV} C k).obj ((coarseJacquet q hn b).obj
    ((coarseInduction.{uG,max uI uV} q hn b).obj A')) ≅ (coarseJacquet p hu b).obj X')

/-- If the Jacquet comparison has sign `z`, the mate on induced representations
has the same sign. -/
theorem terminalMate_component (z : ℂ) (hz : z * z = 1)
    (he : ∀ y, (R.restrict p hu T).lin (SmoothRep.hom e.hom y) = z •
      SmoothRep.hom e'.hom ((Transport.onTerminal.{uI,uG,uV} C F
        (L.restrict q hn (L.induce.{uG,max uI uV} q hn S)) k).lin y)) (x : X) :
    (R.induce.{uG,max uI uV} p hu (Transport.onTerminal.{uI,uG,uV} C F S k)).lin
        (SmoothRep.hom (terminalMate.{uI,uG,uV} C k b p hu hU q hn hN A e) x) =
      z • SmoothRep.hom (terminalMate.{uI,uG,uV} C k b p hu hU q hn hN A' e') (T.lin x) := by
  let W := L.restrict q hn (L.induce.{uG,max uI uV} q hn S)
  let c := (coarseAdjunction.{uG,max uI uV} q hn b hN).counit
  let D := terminal.{uI,uG,uV} C k
  have hc := Transport.onTerminal_square.{uI,uG,uV} C F k W S (c.app A) (c.app A')
    (L.counit.{uG,max uI uV} q hn hN S)
  have hi := Transport.inv_square (Transport.onTerminal.{uI,uG,uV} C F W k)
    (R.restrict p hu T) e e' z z hz he
  refine R.transpose.{uG,max uI uV} p hu hU T (Transport.onTerminal.{uI,uG,uV} C F S k)
    (e.inv ≫ D.map (c.app A)) (e'.inv ≫ D.map (c.app A')) z ?_ x
  intro v
  change (Transport.onTerminal.{uI,uG,uV} C F S k).lin
    (SmoothRep.hom (D.map (c.app A)) (SmoothRep.hom e.inv v)) =
    z • SmoothRep.hom (D.map (c.app A')) (SmoothRep.hom e'.inv ((R.restrict p hu T).lin v))
  rw [hc, hi, map_smul]

end Langlands.Aubert.Twisted
