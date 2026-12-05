import Langlands.Covering.Dual.CoverDualInstances
import Langlands.Covering.Dual.SymplecticCoverDualProof
import Langlands.Covering.Dual.ModifiedDualGroupOfEquivProof
import Langlands.Covering.Dual.ModifiedDualGroupOfFlipEquivProof
import Langlands.LinearAlgebra.CorootSpanCartanEquivProof

/-! # Dual groups of the covers of type `C`: proof -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Covering.Dual

/-- A simply connected root datum `P` whose base `b` has Cartan matrix `C_{r+1}` is equivalent
to the root datum of a split pinning of `Sp_{2r+2}` over any field `k`, by an equivalence that
matches the simple indices of `b` with those of the pinning. -/
theorem exists_symplecticPinning_rootDatumEquiv {ι X Y : Type u} [AddCommGroup X]
    [AddCommGroup Y] [Finite ι] (P : RootDatum ι X Y) [P.IsReduced] (b : P.Base) (r : ℕ)
    (e : b.support ≃ Fin (r + 1)) (hspan : P.corootSpan ℤ = ⊤)
    (hC : ∀ i j : b.support, P.pairing i j = CartanMatrix.C (r + 1) (e i) (e j))
    (k : Type u) [Field k] :
    ∃ (p : SplitPinning (SymplecticMatrix.groupScheme (Fin (r + 1)) (CommRingCat.of k)))
      (g : RootPairing.Equiv P p.rootDatum),
      ∀ i : ι, i ∈ b.support ↔ g.indexEquiv i ∈ p.base.support := by
  obtain ⟨p, hpspan, e', he'⟩ := SymplecticMatrix.TypeCPinning.exists_splitPinning (r + 1) k
  have : p.rootDatum.IsReduced := p.isReduced
  let e'' : b.support ≃ p.base.support := e.trans e'.symm
  obtain ⟨g, hg⟩ := Langlands.LinearAlgebra.corootSpanCartanEquiv ι X Y p.rootIndex _ _
    P p.rootDatum b p.base hspan hpspan e'' (fun i j => by
      rw [he', hC]
      simp [e''])
  refine ⟨p, g, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · rw [hg ⟨i, hi⟩]
    exact (e'' ⟨i, hi⟩).property
  · have hj : g.indexEquiv (e''.symm ⟨g.indexEquiv i, hi⟩) = g.indexEquiv i := by
      rw [hg, Equiv.apply_symm_apply]
    rw [← g.indexEquiv.injective hj]
    exact (e''.symm ⟨g.indexEquiv i, hi⟩).property

/-- `SymplecticCoverDualGroupStatement` follows from `SymplecticCoverDualStatement` and the two
transfers `ModifiedDualGroupOfEquivStatement` and `ModifiedDualGroupOfFlipEquivStatement`. -/
theorem symplecticCoverDualGroup_of_statements
    (hS : SymplecticCoverDualStatement.{u}) (hE : ModifiedDualGroupOfEquivStatement.{u})
    (hF : ModifiedDualGroupOfFlipEquivStatement.{u}) :
    SymplecticCoverDualGroupStatement.{u} := by
  intro ι X Y _ _ _ _ P _ b r e hspan hC Q hQ hQ1 k _ n hn
  have hS' := hS ι X Y P b r e hspan hC Q hQ hQ1 n hn
  refine ⟨fun hodd => hE ι X Y P Q n hn hQ (hS'.1 hodd) b k, fun heven => ?_⟩
  obtain ⟨p, g, hg⟩ := exists_symplecticPinning_rootDatumEquiv P b r e hspan hC k
  exact ⟨p, hF ι X Y P Q n hn hQ (hS'.2 heven) b k _ p g hg⟩

/-- For a simply connected root datum of type `C_{r+1}` with a Weyl-invariant quadratic form
taking the value `1` at the coroot of the long simple root, and over every field `k`: for odd
`n` the dual group of the cover is isomorphic, as a pinned group, to the dual group of the cover
of degree one; for even `n` it is isomorphic, as a pinned group, to `Sp_{2r+2}` over `k` with
one of its pinnings. -/
theorem symplecticCoverDualGroup : SymplecticCoverDualGroupStatement.{u} :=
  symplecticCoverDualGroup_of_statements symplecticCoverDual modifiedDualGroupOfEquiv
    modifiedDualGroupOfFlipEquiv

end Langlands.Covering.Dual
