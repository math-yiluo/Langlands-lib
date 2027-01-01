import Langlands.Endoscopy.Cover.Levi.Baer

/-! # The empty summand, interchange and reassociation of torus covers -/

noncomputable section
open AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u r s v a b w

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [TopologicalSpace F] [TopologicalSpace K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {I : Type r} {J : Type s} {R : Type v} [Finite I] [Finite J] [Finite R]
  {A : CoverDatum F K T I} {B : CoverDatum F K T J} {D : CoverDatum F K T R}
  {e : (I ⊕ J) ≃ R} {hA : A.IsDoubleCover} {hB : B.IsDoubleCover} {hD : D.IsDoubleCover}

namespace BaerComparison

variable (c : A.BaerComparison B D e hA hB hD)

theorem merge_fst (x : A.Pairs B) : D.projection (c.merge x) = A.projection x.val.1 :=
  c.base (A.sumQuotient B hA hB x)

theorem merge_snd (x : A.Pairs B) : D.projection (c.merge x) = B.projection x.val.2 :=
  (c.merge_fst x).trans x.property

end BaerComparison

/-- The split cover with no orbit factors. -/
def IsEmptyComparison (w : (rootsOfUnity 2 ℂ × Lie.AffinePoints T.toGrp F) ≃ₜ* A.DoubleCover) :
    Prop :=
  (∀ z t, A.projection (w (z,t)) = t) ∧ (∀ z, w (z,1) = A.inl z) ∧
  ∀ p : A.FullTuple, w (p.1, p.2.val.1) = A.present p

/-- A reindexing carries each tuple coordinate and retains both the base and the sign. -/
def IsTupleReindex (i : I → R) (w : A.DoubleCover ≃ₜ* D.DoubleCover) : Prop :=
  (∀ x, D.projection (w x) = A.projection x) ∧ (∀ z, w (A.inl z) = D.inl z) ∧
  ∀ p : A.FullTuple, ∃ q : D.FullTuple, q.1 = p.1 ∧ q.2.val.1 = p.2.val.1 ∧
    (∀ x, q.2.val.2 (i x) = p.2.val.2 x) ∧ w (A.present p) = D.present q

end CoverDatum

open CoverDatum

/-- Unit and symmetry for a binary partition, and equality on every triple for two
parenthesizations with the same three inclusions into the final set of indices. -/
def BaerCoherenceStatement : Prop :=
  ∀ {F K : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (_ : IsTorus T.toGrp)
    {I : Type r} {J : Type s} {R : Type v} [Finite I] [Finite J] [Finite R]
    {A : CoverDatum F K T I} {B : CoverDatum F K T J} {D : CoverDatum F K T R}
    {hA : A.IsDoubleCover} {hB : B.IsDoubleCover} {hD : D.IsDoubleCover},
    (∀ {e : (I ⊕ J) ≃ R} (c : A.BaerComparison B D e hA hB hD), A.IsPartition B D e →
      (let e' := (Equiv.sumComm J I).trans e
       B.IsPartition A D e' ∧ ∀ c' : B.BaerComparison A D e' hB hA hD,
        ∀ p : A.Pairs B, c'.merge ⟨p.val.swap, p.property.symm⟩ = c.merge p) ∧
      (IsEmpty I → ∃ (w : (rootsOfUnity 2 ℂ × Lie.AffinePoints T.toGrp F) ≃ₜ* A.DoubleCover)
        (g : B.DoubleCover ≃ₜ* D.DoubleCover) (hw : IsEmptyComparison (A := A) w),
        IsTupleReindex (A := B) (D := D) (fun j => e (.inr j)) g ∧
        ∀ z y, c.merge ⟨(w (z, B.projection y), y), hw.1 _ _⟩ = D.inl z * g y) ∧
      (IsEmpty J → ∃ (w : (rootsOfUnity 2 ℂ × Lie.AffinePoints T.toGrp F) ≃ₜ* B.DoubleCover)
        (g : A.DoubleCover ≃ₜ* D.DoubleCover) (hw : IsEmptyComparison (A := B) w),
        IsTupleReindex (A := A) (D := D) (fun i => e (.inl i)) g ∧
        ∀ z x, c.merge ⟨(x, w (z, A.projection x)), (hw.1 _ _).symm⟩ = D.inl z * g x)) ∧
    ∀ {L : Type w} {P : Type a} {Q : Type b} [Finite L] [Finite P] [Finite Q]
      {C : CoverDatum F K T L} {AB : CoverDatum F K T P} {BC : CoverDatum F K T Q}
      {hC : C.IsDoubleCover} {hAB : AB.IsDoubleCover} {hBC : BC.IsDoubleCover}
      {i : (I ⊕ J) ≃ P} {j : (J ⊕ L) ≃ Q} {k : (P ⊕ L) ≃ R} {l : (I ⊕ Q) ≃ R}
      (ab : A.BaerComparison B AB i hA hB hAB) (bc : B.BaerComparison C BC j hB hC hBC)
      (left : AB.BaerComparison C D k hAB hC hD) (right : A.BaerComparison BC D l hA hBC hD),
      (∀ x, k (.inl (i (.inl x))) = l (.inl x)) →
      (∀ y, k (.inl (i (.inr y))) = l (.inr (j (.inl y)))) →
      (∀ z, k (.inr z) = l (.inr (j (.inr z)))) →
      ∀ x y z (hxy : A.projection x = B.projection y) (hyz : B.projection y = C.projection z),
        let xy : A.Pairs B := ⟨(x,y), hxy⟩
        let yz : B.Pairs C := ⟨(y,z), hyz⟩
        left.merge ⟨(ab.merge xy,z), (ab.merge_snd xy).trans hyz⟩ =
          right.merge ⟨(x,bc.merge yz), hxy.trans (bc.merge_fst yz).symm⟩

end Langlands.Endoscopy.Cover
