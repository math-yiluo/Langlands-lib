import Langlands.Endoscopy.CoTempered.InitialProduct
import Langlands.Representation.Aubert.General.AlternatingOperator

/-! # The alternating operator on a product family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Aubert.General Plancherel SmoothRep SmoothRep.FiniteLengthGrothendieckGroup
open scoped Classical
universe g r i j l

namespace InitialProduct
/-- A family on which the unadjusted alternating operator is defined. -/
structure Family (G : Type g) [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] (ι : Type i) where
  P : Finset ι → Subgroup G
  M : Finset ι → Subgroup G
  U : Finset ι → Subgroup G
  h : ∀ I, IsSemidirectDecomposition (P I) (M I) (U I)
  closed : ∀ I, IsClosed (U I : Set G)
  finite : ∀ I, ParabolicFiniteLength.{g,max g r} (h I) (closed I)

variable {G H K : Type g} [Group G] [Group H] [Group K]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [LocallyCompactSpace K]
    [NonarchimedeanGroup G] [NonarchimedeanGroup H] [NonarchimedeanGroup K]
    {ι : Type i} {κ : Type j} {τ : Type l}

/-- Alternating sum of normalized induction after normalized Jacquet restriction. -/
abbrev Family.op [Fintype ι] (D : Family.{g,r,i} G ι) :=
  alternatingOperator.{i,g,r} D.P D.M D.U D.h D.closed D.finite

/-- The product equivalence matches all three subgroups and the index sizes. -/
structure Splits (D : Family.{g,r,i} G ι) (E : Family.{g,r,j} H κ) (L : Family.{g,r,l} K τ)
    (e : K ≃ₜ* (G × H)) (s : Finset τ ≃ Finset ι × Finset κ) : Prop where
  card : ∀ I : Finset τ, I.card = (s I).1.card + (s I).2.card
  par : ∀ I x, x ∈ L.P I ↔ e x ∈ (D.P (s I).1).prod (E.P (s I).2)
  lev : ∀ I x, x ∈ L.M I ↔ e x ∈ (D.M (s I).1).prod (E.M (s I).2)
  rad : ∀ I x, x ∈ L.U I ↔ e x ∈ (D.U (s I).1).prod (E.U (s I).2)

/-- The external tensor in the given product coordinates. -/
abbrev tensor (e : K ≃ₜ* (G × H)) (A : SmoothRep.{0,g,r} ℂ G) (B : SmoothRep.{0,g,r} ℂ H) :=
  SmoothRep.pullback e (binaryExternalObject A B)
end InitialProduct
open InitialProduct

/-- The two scalars on exact classes multiply under the product decomposition. -/
def InitialProductSumStatement : Prop :=
  ∀ {G H K : Type g} [Group G] [Group H] [Group K]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [LocallyCompactSpace K]
    [NonarchimedeanGroup G] [NonarchimedeanGroup H] [NonarchimedeanGroup K]
    [SecondCountableTopology G] [SecondCountableTopology H] [T2Space G]
    [TotallyDisconnectedSpace G] [SigmaCompactSpace G]
    {ι : Type i} {κ : Type j} {τ : Type l} [Fintype ι] [Fintype κ] [Fintype τ]
    (D : Family.{g,r,i} G ι) (E : Family.{g,r,j} H κ) (L : Family.{g,r,l} K τ)
    (e : K ≃ₜ* (G × H)) (s : Finset τ ≃ Finset ι × Finset κ),
    Splits D E L e s → (∀ I, CompactSpace (Induction.LeftQuotient (D.P I))) →
    (∀ I, CompactSpace (Induction.LeftQuotient (E.P I))) →
    ∀ (A A' : SmoothRep.{0,g,max g r} ℂ G) (B B' : SmoothRep.{0,g,max g r} ℂ H)
      (ha : A.HasFiniteLength) (ha' : A'.HasFiniteLength)
      (hb : B.HasFiniteLength) (hb' : B'.HasFiniteLength) (m n : ℤ),
      D.op (ofRepresentation A ha) = m • ofRepresentation A' ha' →
      E.op (ofRepresentation B hb) = n • ofRepresentation B' hb' →
      ∃ (h : (tensor e A B).HasFiniteLength) (h' : (tensor e A' B').HasFiniteLength),
        L.op (ofRepresentation (tensor e A B) h) =
          (m * n) • ofRepresentation (tensor e A' B') h'

end Langlands.Endoscopy.CoTempered
