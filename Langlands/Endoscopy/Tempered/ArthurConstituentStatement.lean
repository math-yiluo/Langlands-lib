import Langlands.Endoscopy.Tempered.ArthurBranchesStatement
import Langlands.Endoscopy.Tempered.SignedStageStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered PacketTable.Transfers Whittaker
open GenericIntertwining InducedWhittaker FiniteLocal
open scoped Classical

universe u v k i g r o a j t q f h d b l z c₁ c₂ c₃ j' v' t' x

set_option maxHeartbeats 3500000 in
/-- The generic image and action for the connected family, constructing
its splitting from the finite local models. -/
def ArthurConstituentStatement : Prop :=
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
    (P.R.lift P.p P.z.toWeyl).rep ∈ P.H ∧
    ∃ Δ : ∀ d, Splitting.{g,max g v',c₂,c₃} (Y.Y d),
      FixesGeneric Y.T Δ Y.U Y.χ ∧
      ∃ a : Occ Δ, Generic Δ Y.U Y.χ a ∧
        (∀ a', Generic Δ Y.U Y.χ a' → a' = a) ∧
        Nontrivial (functionals Y.M Y.ξ (Y.ρ.rep a.1.val)) ∧ (∀ m, Y.labels a.1.val m = 1) ∧
        ∀ d {V : Type x} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ P.H V)
          (ι : π.IntertwiningMap (Y.Y d)), π.IsIrreducible →
          Nontrivial (functionals Y.U Y.χ π) → ι ≠ 0 →
          (∀ y, Y.T d (ι y) = ι y) ∧
          ∃ i : (Δ d).I, (⟨d,i⟩ : Occ Δ) = a ∧ Set.range ι = Set.range ((Δ d).inc i)

end Langlands.Endoscopy.Tempered
