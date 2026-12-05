import Langlands.Covering.Dual.CoverDualInstances
import Langlands.Covering.Dual.ModifiedDualGroupOfEquivProof
import Langlands.Covering.Dual.ModifiedDualGroupOfFlipEquivProof
import Langlands.Covering.Dual.SymplecticCoverDualProof
import Langlands.GroupScheme.Reductive.SpecialLinearPinningProof
import Langlands.LinearAlgebra.CorootSpanCartanEquivProof

/-! # The dual group of a rank-one simply connected cover with `Q = 1`

Proof of `SpecialLinearTwoCoverDualGroupStatement`: a simply connected root datum of rank one
has Cartan matrix `C₁ = A₁ = (2)`, so the type `C` criterion `SymplecticCoverDualStatement`
applies with `r = 0`. For odd `n` the modified datum is the original one and
`ModifiedDualGroupOfEquivStatement` gives the pinned isomorphism with the dual group of degree
one. For even `n` the modified datum is the dual datum, the pinned `SL₂` of
`specialLinearSimplyConnectedPinning` has root datum equivalent to the original one on the simple
indices, and `ModifiedDualGroupOfFlipEquivStatement` gives the pinned isomorphism with `SL₂`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Module
open Langlands.Covering.BrylinskiDeligne Langlands.GroupScheme

namespace Langlands.Covering.Dual

/-- The rank-one statement follows from the type `C` criterion and the two transfers to dual
groups. -/
theorem specialLinearTwoCoverDualGroup_of (hC : SymplecticCoverDualStatement.{u})
    (hE : ModifiedDualGroupOfEquivStatement.{u})
    (hF : ModifiedDualGroupOfFlipEquivStatement.{u}) :
    SpecialLinearTwoCoverDualGroupStatement.{u} := by
  intro ι X Y _ _ _ _ P _ b e hspan Q hQ hQ1 k _ n hn
  -- The Cartan matrix of a rank-one datum is `C₁ = (2)`.
  have hcartan : ∀ i j : b.support,
      P.pairing i j = CartanMatrix.C (0 + 1) (e i) (e j) := by
    intro i j
    have hij : i = j := e.injective (Subsingleton.elim _ _)
    subst hij
    rw [RootPairing.pairing_same]
    simp [CartanMatrix.C]
  have hC' := hC ι X Y P b 0 e hspan hcartan Q hQ hQ1 n hn
  refine ⟨fun hodd => hE ι X Y P Q n hn hQ (hC'.1 hodd) b k, fun heven => ?_⟩
  have := SpecialLinear.isAffineHom_groupScheme (Fin 2) (CommRingCat.of k)
  obtain ⟨p, hpspan, e', -⟩ := specialLinearSimplyConnectedPinning k 1
  have : p.rootDatum.IsReduced := p.isReduced
  -- The simple indices of `b` and of the pinning of `SL₂` both form one point.
  let eB : b.support ≃ p.base.support := e.trans e'.symm
  have hpair : ∀ i j : b.support, p.rootDatum.pairing (eB i) (eB j) = P.pairing i j := by
    intro i j
    have hij : i = j := e.injective (Subsingleton.elim _ _)
    subst hij
    rw [RootPairing.pairing_same, RootPairing.pairing_same]
  obtain ⟨g, hg⟩ := Langlands.LinearAlgebra.corootSpanCartanEquiv _ _ _ _ _ _ P p.rootDatum
    b p.base hspan hpspan eB hpair
  have hbase : ∀ i : ι, i ∈ b.support ↔ g.indexEquiv i ∈ p.base.support := by
    intro i
    constructor
    · intro hi
      rw [hg ⟨i, hi⟩]
      exact (eB ⟨i, hi⟩).property
    · intro hi
      have he := hg (eB.symm ⟨_, hi⟩)
      rw [Equiv.apply_symm_apply] at he
      exact g.indexEquiv.injective he ▸ (eB.symm ⟨g.indexEquiv i, hi⟩).property
  exact ⟨p, hF ι X Y P Q n hn hQ (hC'.2 heven) b k _ p g hbase⟩

/-- The rank-one statement from the type `C` criterion, with the two published transfers. -/
theorem specialLinearTwoCoverDualGroup_of_symplectic (hC : SymplecticCoverDualStatement.{u}) :
    SpecialLinearTwoCoverDualGroupStatement.{u} :=
  specialLinearTwoCoverDualGroup_of hC modifiedDualGroupOfEquiv modifiedDualGroupOfFlipEquiv

/-- The dual group of a rank-one simply connected cover with `Q = 1` at the simple coroot is
that of the degree-one cover for odd `n` and `SL₂` for even `n`. -/
theorem specialLinearTwoCoverDualGroup : SpecialLinearTwoCoverDualGroupStatement.{u} :=
  specialLinearTwoCoverDualGroup_of_symplectic symplecticCoverDual

end Langlands.Covering.Dual
