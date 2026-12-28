import Langlands.Stabilization.Ordinary.Spectral.PadicInversion
import Langlands.Stabilization.Ordinary.Spectral.PadicInvariant
import Langlands.Stabilization.Local.CompactThetaTransportProof
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! Local spectral inversion through weighted descent on a p-adic character block. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 240000

open Finset Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open scoped Classical CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Ordinary.Spectral

universe p q u v w r i b e z j d s

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F} {n : ℕ}
    {P : PadicCharacters.{p} M n} {J : Type q} (A : P.Rows J)

namespace PadicCharacters.Rows

/-- Compare the leading weighted values by matching a test on the inducing Levi.
The source test has all the prescribed traces simultaneously. -/
def Matches (t : J) (v : Fin n → ℂ) (z : ℂ) : Prop :=
  ∃ (f : Langlands.HarmonicAnalysis.SchwartzBruhat M.G.rationalPoints)
      (y : (A.datum t).Y.tests.Q),
    (∀ a, P.trace a f = v a) ∧
    (∀ h : (A.datum t).pair.rows.regular,
      (A.datum t).Y.tests.eval h.val y = (A.datum t).pair.rows.row h f) ∧
    A.stable t y = z

theorem matches_iff (t : J) (hd : (A.datum t).pair.rows.Determines)
    (v : Fin n → ℂ) (z : ℂ) : A.Matches t v z ↔ A.transform t v = z := by
  constructor
  · rintro ⟨f,y,hf,hy,hz⟩
    have he : (A.datum t).transfer (M.tests.classOf f) = y := by
      apply hd.eq_of_eval_eq
      intro h
      exact ((A.datum t).matchesTests f h).trans (hy h).symm
    rw [← funext hf, A.match_test]
    change A.stable t ((A.datum t).transfer (M.tests.classOf f)) = z
    rwa [he]
  · intro h
    obtain ⟨f,hf⟩ := P.interpolate v
    refine ⟨f,_,hf,(A.datum t).matchesTests f,?_⟩
    change A.row t f = z
    rw [← A.match_test, funext hf, h]

end PadicCharacters.Rows

/-- The common ordinary Levi system at a fixed height. Each component of the
leading row is a weighted character before the proper Levi subtractions. -/
structure PadicBlock (n : ℕ) where
  Λ : Type s
  [order : PartialOrder Λ]
  [finite : Fintype Λ]
  [top : OrderTop Λ]
  B : Λ → Tests.{u,v}
  C : CompactSystem B
  weighted : ∀ l, (B l).Test →ₗ[ℂ] (Fin n → ℂ)
  recursion : C.Recursion weighted (C.compactTheta weighted)

attribute [instance] PadicBlock.order PadicBlock.finite PadicBlock.top

namespace PadicBlock

variable (U : PadicBlock.{u,v,s} n)

def invariant (x : (U.B ⊤).Q) : Fin n → ℂ := U.C.compactTheta U.weighted ⊤ x

/-- A change of Levi tests for one inducing datum. Several parabolics may
contribute to one component of either matrix. -/
structure Change (t : J) (K : PadicInvariant.{u,v,w,r,i,b,e,z,j,d} F) where
  tests : ∀ g l, (U.B g).Test →ₗ[ℂ] (K.H.B l).Test
  classes : ∀ g l, (U.B g).Q →ₗ[ℂ] (K.H.B l).Q
  commutes : U.C.MatrixChange K.H.D.ordinary classes tests
  determines : (A.datum t).pair.rows.Determines
  matching : ∀ g f, A.Matches t (U.weighted g f) (∑ l, K.J l (tests g l f))

namespace Change

variable {A U} {t : J} {K : PadicInvariant.{u,v,w,r,i,b,e,z,j,d} F}
    (B : Change A U t K)

include B in
theorem transport (g : U.Λ) (x : (U.B g).Q) :
    A.transform t (U.C.compactTheta U.weighted g x) =
      ∑ l, K.H.D.invariant K.J l (B.classes g l x) := by
  have hc : CompactSystem.OrdinaryChange U.weighted K.J (A.transform t) B.tests :=
    fun g f => (A.matches_iff t B.determines _ _).mp (B.matching g f)
  exact ((CompactSystem.compactThetaTransport.1 U.C K.H.D.ordinary U.weighted K.J _ _
    U.recursion K.recursion (A.transform t) B.tests hc).1 B.classes B.commutes g x)

end Change

variable {κ : Type*} (term : κ → PadicInvariant.{u,v,w,r,i,b,e,z,j,d} F)

/-- A compact input in the comparison for `t`. Its class is the top component
of the transported test, with no proper components at this input. -/
structure Evaluation (t : J) (x : (U.B ⊤).Q) where
  k : κ
  change : Change A U t (term k)
  f : ((term k).H.A ⊤).Test
  represents : ((term k).H.A ⊤).classOf f = (term k).H.f
  top : change.classes ⊤ ⊤ x = ((term k).H.B ⊤).classOf ((term k).H.D.incl ⊤ f)
  proper : ∀ l, l ≠ ⊤ → change.classes ⊤ l x = 0

variable {A U term} {t : J} {x : (U.B ⊤).Q}

def Evaluation.value (B : Evaluation A U term t x) : ℂ :=
  (term B.k).H.C.invariantE ⊤ (((term B.k).H.B ⊤).classOf ((term B.k).H.D.incl ⊤ B.f))

/-- Invert the translated sums using only the local rows in the finite inverse. -/
def endoscopic (c : J →₀ ℂ) (E : ∀ t : c.support, Evaluation A U term t.val x) : ℂ :=
  ∑ t : c.support, c t.val * (E t).value

variable (D : ∀ k, (term k).Descent) (h : ∀ k, (D k).Regular) (rank : κ → ℕ)
    (lower : ∀ k (l : (term k).H.Λ), l ≠ ⊤ → ∃ m, rank m < rank k ∧
      (term k).comparison.endoscopic l = (term m).comparison.endoscopic ⊤ ∧
      (term k).comparison.ordinary l = (term m).comparison.ordinary ⊤)

include D h rank lower in
theorem Evaluation.transformed (B : Evaluation A U term t x) :
    B.value = A.transform t (U.invariant x) := by
  rw [value, PadicInvariant.on_test term D h rank lower B.k B.f B.represents,
    invariant, B.change.transport, sum_eq_single_of_mem ⊤ (mem_univ _), B.top]
  intro l _ hl
  rw [B.proper l hl, map_zero]

include D h rank lower in
theorem endoscopic_eq {a : Fin n} {c : J →₀ ℂ} (hc : A.Inverts a c)
    (E : ∀ t : c.support, Evaluation A U term t.val x) :
    endoscopic c E = U.invariant x a := by
  rw [endoscopic, ← A.recover hc (U.invariant x),
    ← sum_attach c.support (fun t => c t * A.transform t (U.invariant x))]
  exact sum_congr rfl fun t _ => congrArg (c t.val * ·) ((E t).transformed D h rank lower)

include D h rank lower in
theorem exists_uniform (A : P.Rows J) (U : PadicBlock.{u,v,s} n) (a : Fin n)
    (detect : ∀ f, (∀ t, A.row t f = 0) → P.trace a f = 0) :
    ∃ c, A.Inverts a c ∧ ∀ x : (U.B ⊤).Q,
      ∀ E : ∀ t : c.support, Evaluation A U term t.val x,
        endoscopic c E = U.invariant x a := by
  obtain ⟨c,hc⟩ := A.exists_inverse a detect
  exact ⟨c,hc,fun _ E => endoscopic_eq D h rank lower hc E⟩

end PadicBlock
end Langlands.Stabilization.Ordinary.Spectral
