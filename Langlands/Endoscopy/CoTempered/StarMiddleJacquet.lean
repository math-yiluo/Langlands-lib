import Langlands.Endoscopy.CoTempered.StarMiddleSeries

/-! # Jacquet restriction in the residual coordinate of a Levi -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient
universe t v k i g r o u

/-- The coordinate homomorphism from a subgroup of a table Levi, using
the given projection on its residual factor. -/
def TableLevi.residualCoordinates {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
    {E : Type u} [Field E] [TopologicalSpace E] {H H' : B.C.G} {n : ℕ}
    (L : TableLevi B E H H' n) {A : Subgroup L.M} {C : Subgroup (B.Y.group H').X}
    (f : A →* C) : A →* GeneralLinear n E × C :=
  ((MonoidHom.fst _ _).comp (L.equiv.toMonoidHom.comp A.subtype)).prod f

/-- For a radical in the residual coordinate, normalized Jacquet restriction
passes through tensoring with the general linear representation. -/
def StarMiddleJacquetStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' M : B.C.G} {n : ℕ} (L : TableLevi B E H H' n) (P : TableLevi B E H' M n)
    [LocallyCompactSpace L.M] (N A : Subgroup L.M) (hc : IsClosed (N : Set L.M))
    (hn : A ≤ Subgroup.normalizer (N : Set L.M)) (e : N ≃ₜ* P.U) (f : A →* P.M),
    (∀ x : N, L.equiv x.val = (1,(e x).val)) →
    (∀ a : A, (L.equiv a.val).2 = (f a).val) →
    ∀ (Y : SmoothRep.{0,u,r} ℂ (GeneralLinear n E)) (Q : SmoothRep.{0,g,r} ℂ (B.Y.group H').X),
      letI := LocalGroup.isNonarchimedean (B.Y.group H)
      let Z := (L.tensorLeft Y).obj Q
      let J := (normalizedJacquetFunctor N A hc hn).obj Z
      let J' := jacquet P Q
      Nonempty (J.representation.Equiv
        ((outerTensor Y.representation J'.representation).comp (L.residualCoordinates f)))

end Langlands.Endoscopy.CoTempered
