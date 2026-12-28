import Langlands.Endoscopy.CoTempered.InitialFiber
import Langlands.Representation.Smooth.FiniteLengthGrothendieckFunctor

/-! # Carrying the preceding GL factors through a Jacquet column -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification SmoothRep SmoothRep.IrreducibleGrothendieckProof
open VirtualRepresentation MixedProductTensor
open _root_.CategoryTheory
open scoped Classical
universe t v k i g r o h

namespace InitialPrefix
variable {M R : Type g} [Group M] [TopologicalSpace M] [Group R] [TopologicalSpace R]
    {G : Type h} [Group G] [TopologicalSpace G]

/-- Attach the fixed first factor and return to the chosen coordinates. -/
def pack (e : M ≃ₜ* G × R) (ξ : SmoothRep.{0,h,r} ℂ G) :
    SmoothRep.{0,g,r} ℂ R ⥤ SmoothRep.{0,g,r} ℂ M :=
  CategoryTheory.Prod.sectR ξ (SmoothRep.{0,g,r} ℂ R) ⋙ externalFunctor ⋙ pullbackFunctor e

end InitialPrefix
open InitialPrefix

/-- A filtered residual column can be carried through any fixed admissible
simple prefix if the two tests agree on the simple factors of that module. -/
def InitialPrefixStatement : Prop :=
  ∀ {G : Type h} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {M R : Type g} [Group M] [TopologicalSpace M] [Group R] [TopologicalSpace R]
    (e : M ≃ₜ* G × R) (ξ : SmoothRep.{0,h,r} ℂ G), ξ.IsAdmissible → ξ.IsIrreducible →
    let F := pack e ξ
    PreservesFiniteLengthShortExact F ∧
    ∃ (fin : PreservesFiniteLength F) (push : IrreducibleIsoClass.{0,g,r} ℂ R →
      IrreducibleIsoClass.{0,g,r} ℂ M),
      (∀ (A : SmoothRep.{0,g,r} ℂ R) (hi : A.IsIrreducible), ∃ ht : (F.obj A).IsIrreducible,
        push (irreducibleIsoClass A hi) = irreducibleIsoClass (F.obj A) ht) ∧
      ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
        {B : PacketTable.{t,v,k,i,g,r,o} K} {H : B.C.G}
        (tag : B.S.Irr H → IrreducibleIsoClass.{0,g,r} ℂ R)
        (X : FiniteLengthObject.{0,g,r} ℂ R) (x : TableIrr B →₀ ℕ)
        (P : IrreducibleIsoClass.{0,g,r} ℂ R → Prop) (Q : IrreducibleIsoClass.{0,g,r} ℂ M → Prop),
        (∀ (A : SmoothRep.{0,g,r} ℂ R) (hi : A.IsIrreducible), IsSubquotient A X.val →
          (Q (push (irreducibleIsoClass A hi)) ↔ P (irreducibleIsoClass A hi))) →
        (compositionFactors X).filter P = InitialFiber.read tag x →
        (compositionFactors (FiniteLengthGrothendieckGroup.mapObject F fin X)).filter Q =
          InitialFiber.read (push ∘ tag) x

end Langlands.Endoscopy.CoTempered
