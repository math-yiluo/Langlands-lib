import Langlands.Ngo.Nonstandard.PlaceFactor
import Langlands.Ngo.Nonstandard.NeutralSequence
import Langlands.Ngo.Nonstandard.StableTrace

/-! # Stable trace comparison from local Lie identities at all contributing places -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting GroupScheme GaloisPoint GaloisPointComparison AlgebraicGeometry.PointTopology

universe u v w r s

attribute [local instance] PlaceFactor.cat PlaceFactor.finite_fixed
  NeutralSequence.middle_lft NeutralSequence.quotient_lft

/-- A global presentation with local factors at all contributing places.
The group `G` models the product of the local neutral groups, with a finite
surjection from its identity component to the kernel of the global projection. -/
structure ReverseProduct (E : Type u) [Field E] [Finite E]
    {I : Type r} (V : I → PlaceFactor.{v,w,s}) where
  G : CommGroupScheme (Spec (.of E))
  [lft : LocallyOfFiniteType G.X.hom]
  fixed : (finiteTypeIdentityComponent G.toGrp).affinePoints (CommAlgCat.of E E) ≃
    ∀ i, (V i).fixed
  seq : NeutralSequence E G E
  [qc : QuasiCompact seq.P.X.hom]
  Y : Over (Spec (.of E))
  [space_lft : LocallyOfFiniteType Y.hom]
  [space_qc : QuasiCompact Y.hom]
  [sep : IsSeparated Y.hom]
  action : SchemeAction seq.P.toGrp Y
  decompose : SchemeTwists E seq.P action ≌ (∀ i, (V i).C)

namespace ReverseProduct
attribute [local instance] lft qc space_lft space_qc sep

variable {E : Type u} [Field E] [Finite E] {I : Type r} [Fintype I]
    {V : I → PlaceFactor.{v,w,s}} (L : ReverseProduct E V)

theorem finite : GroupoidCardinality.IsFinite (SchemeTwists E L.seq.P L.action) :=
  (GroupoidCardinality.IsFinite.pi fun i => (V i).finite).of_equivalence L.decompose

/-- Extract the quotient neutral order. Each local mass then contains exactly
one factor from the kernel of the neutral projection. -/
theorem product :
    (neutralOrder E L.seq.P E : ℂ) * stableCard L.finite =
      (neutralOrder E L.seq.A E : ℂ) * ∏ i, (V i).mass := by
  have h : neutralOrder E L.G E = Nat.card (∀ i, (V i).fixed) := Nat.card_congr L.fixed
  rw [L.seq.order_eq, h, Nat.cast_mul, mul_assoc, PlaceFactor.prod_mass,
    stableCard_equivalence L.decompose L.finite (GroupoidCardinality.IsFinite.pi fun i => (V i).finite)]

variable (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar E).Prime] [Fact (ringChar E ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure E)).Prime] [Fact (ringChar (AlgebraicClosure E) ≠ ℓ)]

theorem trace (j : PadicAlgCl ℓ ≃+* ℂ) :
    j (stableTrace ℓ E L.seq.P L.action) = (neutralOrder E L.seq.A E : ℂ) * ∏ i, (V i).mass :=
  (stableTrace_eq ℓ E L.seq.P L.action L.finite j).trans L.product

/-- Compare the stable traces using paired local Lie integrals and an
isogeny between the neutral quotients. -/
theorem trace_eq_of_matches (p : I → PairedPlace)
    (A : ReverseProduct E (fun i => (p i).left)) (B : ReverseProduct E (fun i => (p i).right))
    (q : finiteTypeIdentityComponent A.seq.A.toGrp ⟶ finiteTypeIdentityComponent B.seq.A.toGrp)
    [IsFinite q.hom.hom.left] [Surjective q.hom.hom.left] (h : ∀ i, (p i).Matches) :
    stableTrace ℓ E A.seq.P A.action = stableTrace ℓ E B.seq.P B.action := by
  let j := GaloisRepresentation.padicAlgClComplexEquiv ℓ
  apply j.injective
  rw [A.trace ℓ j, B.trace ℓ j, neutralOrder_eq_of_isogeny E A.seq.A B.seq.A q E]
  exact congrArg ((neutralOrder E B.seq.A E : ℂ) * ·)
    (Finset.prod_congr rfl fun i _ => (p i).matches_iff.mp (h i))

end ReverseProduct
end Langlands.Ngo.Nonstandard
