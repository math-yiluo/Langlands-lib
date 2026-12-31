import Langlands.Endoscopy.Classification.TranslatedLifts
import Langlands.Endoscopy.Classification.LevelRowSums
import Langlands.Endoscopy.Classification.LateProductTests

/-! # Two evaluations of a Hecke class on a translated component -/

noncomputable section
namespace Langlands.Endoscopy.Classification.Late
open Langlands.Global GlobalPacket Packet Parameter.GlobalGL
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe e u d v w b a m n

variable {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {τ : E ≃+* E} {s : Blocks τ} {Q : Type u}
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{d}} {N : ℕ} {Z X : HeckeStage F} {J : Type b} {I : Type a} [Fintype I]

/-- Matching data on one level. The proper expansions are given per datum,
while the rows are grouped per eigenvalue family on the ambient side. -/
structure TranslatedLevel (G : Index Q) (i : s.Index) (roots : PairFactors s)
    (P : HeckeParameter Z K A N) (R : HeckeRanks F K A) (ψ : LinearParameters A N)
    (H : HeckeSystem X J) (q : ↥(X.U.CA X.D) → Z.U.CA Z.D)
    (U : ℝ → X.U.LevelParts X.D) (C' : ℝ → H.Classes)
    (value : s.family.Full → ℂ) (term : I → ℂ) where
  S : Finset (FinitePlace F)
  contains : X.V ⊆ S
  f : X.Level S
  y : H.Tests
  matching : H.Matching S f y
  lifts : TranslatedLifts.{e,u,b,m,n} s G i ↥(H.active S)
  weights : ∀ j : ↥(H.active S), H.iota j.val = lifts.orbits.weight j
  proper : ∀ j : ↥(H.active S), ∃ σ, ProperValue.{d,v,w,n,b} P R ψ H q C' j.val (y j.val) σ
    (lifts.orbits.parts j) (fun p => parityCharacter (splitParity roots (lifts.vector j p)))
    (fun p => value (s.family.gen i + (lifts.orbits.element j p).val))
  rows : LevelRows (q ∘ classOf) (P.c ψ) (U (P.t ψ) S f) term

namespace TranslatedLevel
variable {G : Index Q} {i : s.Index} {roots : PairFactors s}
    {P : HeckeParameter Z K A N} {R : HeckeRanks F K A} {ψ : LinearParameters A N}
    {H : HeckeSystem X J} {q : ↥(X.U.CA X.D) → Z.U.CA Z.D}
    {U : ℝ → X.U.LevelParts X.D} {C' : ℝ → H.Classes} {C : ℝ → X.U.ClassParts X.D}
    {value : s.family.Full → ℂ} {term : I → ℂ}
    (T : TranslatedLevel.{e,u,d,v,w,b,a,m,n} G i roots P R ψ H q U C' value term)

/-- Expand at the composite embeddings, then move the split signs into
one ambient sign and sum the endoscopic orbits. -/
theorem stable (lower : LateLowerLiftsStatement.{d,v,w,n,b})
    (below : R.Below N) (sep : P.Separates) (inj : Function.Injective P.c)
    (ell : Elliptic A ψ.val.val) (hs : H.Specializes P q C C')
    (sign : LateSplitSignStatement.{e}) (h : roots.Signs) (ho : OddPairs roots) :
    P.form q C ψ (includeLevel T.f) =
      cosetValue s G.kind (fun y => h.epsilon ((arthur s G.kind).val + y) * value y)
        (s.family.gen i) := by
  rw [hs.level ψ T.S T.contains T.f T.y T.matching]
  refine Eq.trans ?_ (T.lifts.regroup sign roots h ho value)
  rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨σ,D,hf,⟨w⟩⟩ := T.proper j
  rw [T.weights j]
  exact congrArg (HMul.hMul (T.lifts.orbits.weight j))
    (lower P R ψ below sep inj ell H q C' j.val σ D (T.y j.val) hf _ _ _ w).2

include T in
theorem compare (lower : LateLowerLiftsStatement.{d,v,w,n,b})
    (below : R.Below N) (sep : P.Separates) (inj : Function.Injective P.c)
    (ell : Elliptic A ψ.val.val) (hs : H.Specializes P q C C')
    (sign : LateSplitSignStatement.{e}) (h : roots.Signs) (ho : OddPairs roots)
    {L : ℝ → X.D.space →ₗ[ℂ] ℂ} {V : ℝ → H.Forms} {U' : ℝ → H.Levels}
    (ex : H.Expansions L U V C U' C') (ht : 0 ≤ P.t ψ) :
    cosetValue s G.kind (fun y => h.epsilon ((arthur s G.kind).val + y) * value y)
      (s.family.gen i) = ∑ k, term k :=
  (T.stable lower below sep inj ell hs sign h ho).symm.trans
    (LevelRows.form P ψ q (L := L) (U := U) (ex.trace _ ht) T.contains T.f T.rows)

end TranslatedLevel
end Langlands.Endoscopy.Classification.Late
