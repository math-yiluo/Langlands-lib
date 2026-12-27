import Langlands.Endoscopy.Tempered.ArthurBranchesStatement
import Langlands.Endoscopy.Tempered.SignedStageStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered PacketTable.Transfers Whittaker
open GenericIntertwining InducedWhittaker FiniteLocal HarmonicAnalysis
open scoped Classical

universe u v k i g r o a j t q f h d b l z c₁ c₂ c₃ j' v' t' s' k'

set_option maxHeartbeats 4500000 in
/-- The connected source coefficient from shifted Jacquet charts and a
finite selection of the packet operators. Each splitting counts copies. -/
def ArthurSelectionStatement : Prop :=
  ∀ (P : TablePlace.{u,v,k,i,g,r,o,a}) [NonarchimedeanGroup (P.B.group P.x).X]
    [SecondCountableTopology (P.B.group P.x).X]
    [NonarchimedeanGroup P.H] [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]
    (S : P.SignedSource.{u,v,k,i,g,r,o,a,j,t,q,f,h})
    (Y : P.SelectedSource.{u,v,k,i,g,r,o,a,j',v',t'})
    (e : Equiv.Perm (Fin P.p.t))
    (Z : ∀ c : P.p.Class, P.R.GenericRealization P.p c)
    (A : ∀ c, ArthurOperatorData.{g,r,d,b,l,0} ((Z c).model.rep (P.R.linear.inducing P.p c))
      (Z c).lift (Z c).scalar (Z c).family),
    let charts := S.Charts.{u,v,k,i,g,r,o,a,j,t,q,f,h,d,b,l,z} e Z A
    Y.Geometry.{u,v,k,i,g,r,o,a,c₁,c₂,c₃,j',v',t'} →
    ((S.ConnectedLines ∧
      Cells P.parabolic (model P).project (model P).half Y.N Y.η
        (S.A.prod S.N₀) (character S.α S.ξ) ∧
      (∀ b, IsSmooth ((P.inducingAt b).comp (model P).project)) ∧ charts ⊤ Y.N Y.η 1) ∨
     (P.B.TrivialEndpoint ∧ P.p.residual.G = Index.splitEven 0 ∧
      S.OrdinaryCells Y.N Y.η P.H ∧ charts P.H Y.N Y.η 1)) →
    (S.Ordinary Y.N Y.η ∨ S.CommonCell Y.N Y.η) ∧
    Y.Conditions.{u,v,k,i,g,r,o,a,j',v',t',c₁,c₂,c₃} ∧
    (∀ d (ℓ : functionals Y.U Y.χ (Y.Y d)) y, ℓ.val (Y.T d y) = ℓ.val y) ∧
    ∃ adm : ∀ d, IsAdmissible (Y.Y d),
      (Function.Involutive P.c →
        (∀ f, P.R.value P.p P.z (P.extend f) = Y.op adm (outerAverage P.c f)) ∧
        ∃ f, Y.op adm (outerAverage P.c f) ≠ 0) ∧
      ∀ Δ : ∀ d, Splitting.{g,max g v',s',k'} (Y.Y d),
        FixesGeneric Y.T Δ Y.U Y.χ ∧
        ∃ c : Occ Δ → ℂ, Diagonal Y.T Δ c ∧
          (∀ f, Y.op adm f = ∑ a, c a * theta P.haar Δ a f) ∧
          (∃ a : Occ Δ, Generic Δ Y.U Y.χ a ∧
            (∀ a', Generic Δ Y.U Y.χ a' → a' = a) ∧ c a = 1 ∧
            Nontrivial (functionals Y.M Y.ξ (Y.ρ.rep a.1.val)) ∧
            ∀ m, Y.labels a.1.val m = 1) ∧
          (∑ a, if Generic Δ Y.U Y.χ a then c a else 0) = 1 ∧
          ∃ f : SchwartzBruhat P.H, f ≠ 0 ∧
            (∀ a, theta P.haar Δ a f = if Generic Δ Y.U Y.χ a then 1 else 0) ∧
            Y.op adm f = 1

end Langlands.Endoscopy.Tempered
