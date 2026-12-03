import Langlands.Automorphic.GeneralLinearResidualSpehDatumExistenceStatement
import Langlands.Global.Factors.CuspidalSupportUniquenessProof

/-! # From one finite-place Speh datum to all finite-place data

Cuspidal-support uniqueness reindexes any datum of the realized summand to the chosen
datum of Speh type. Taking the multiset of cuspidal classes preserves this equality. -/

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global

/-- A finite-place cuspidal datum of Speh type for each noncuspidal discrete summand
determines the multiset of classes of every finite-place cuspidal datum of that summand. -/
theorem generalLinearResidualSpehDatumExistenceReduction :
    GeneralLinearResidualSpehDatumExistenceReductionStatement := by
  intro hExists F _ _ _ r P hP hcusp Q j hj k n hn T T₀ h hQ
  obtain ⟨k', n', hn', T', T₀', h', hQ', m, d, S, hm, hS, hSpeh⟩ :=
    hExists F r P hP hcusp Q j hj
  obtain ⟨e, he⟩ :=
    cuspidalSupportUniqueness.{0, 0} F r k k' n n' hn hn' T T' T₀ T₀' h h' Q hQ hQ'
  let classes (i : Fin k) : PositiveRankCuspidalClass F := ⟨n i, (T i).isoClass⟩
  let witnessClasses (i : Fin k') : PositiveRankCuspidalClass F := ⟨n' i, (T' i).isoClass⟩
  refine ⟨m, d, S, hm, hS, Eq.trans ?_ hSpeh⟩
  calc
    Finset.univ.val.map classes = Finset.univ.val.map (witnessClasses ∘ e) :=
      congrArg (fun f => Finset.univ.val.map f) (funext he)
    _ = (Finset.univ.val.map e).map witnessClasses := (Multiset.map_map _ _ _).symm
    _ = Finset.univ.val.map witnessClasses := by rw [Multiset.map_univ_val_equiv]

end Langlands.Automorphic.DiscreteHeckeIsolation
