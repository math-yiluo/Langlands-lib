import Langlands.Endoscopy.Weighted.DiagonalDiscriminant
import Langlands.Endoscopy.Weighted.AuxiliaryValue

/-! # Equivariant sections with ambient regularity and an elliptic auxiliary value -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Nonstandard Ngo InvariantCoordinates MvPolynomial Filter

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] (P : DiagonalPencil k K n)
    {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {R : RootDatum ι U V}
    {D : BasedDatum} {S : Set D.I} (C : LeviQuotientChart D S R)
    [Module.Free ℤ U] [Module.Finite ℤ U]
    (δ : rootsOfUnity n K →* R.Aut)

/-- Linear coordinates and the two values prescribed on the split fibre. -/
structure RegularData (L : Type*) [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [Finite L] where
  T : ToralGenerators k R
  linear : LinearAction T δ
  split : ToralPoint D k
  regular : ToralRegular split
  aux : C.AuxiliaryValue k K L

namespace RegularData

include P in
theorem exists_extension [Finite ι] (hW : IsUnit (Nat.card D.datum.weylGroup : k))
    (hq : Nat.card D.I < Nat.card k) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L)
      (_ : Finite L), Module.finrank K L = Nat.card (leviWeyl D S) ∧
        Nonempty (RegularData (k := k) C δ L) := by
  obtain ⟨s, hs, _⟩ := exists_regular_frobenius (D := D) k k 1 (one_pow _) hW hq
  obtain ⟨T, ht⟩ := exists_linear_of_regular (k := k) δ C hs hW P.deck_card_unit
  have hq' : Nat.card D.I < Nat.card K :=
    hq.trans_le (Nat.card_le_card_of_injective _ (algebraMap k K).injective)
  obtain ⟨L, _, _, _, _, _, hL, ⟨a⟩⟩ :=
    LeviQuotientChart.AuxiliaryValue.exists_extension C k K hW hq'
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hL,
    ⟨T, ht, s, hs, a⟩⟩

variable {C δ} {L : Type*} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [Finite L] (A : RegularData (k := k) C δ L)
    {ρ : rootsOfUnity n K →* D.datum.Aut}

local notation "I" => Fin (Module.finrank ℤ U)

/-- Extension to the splitting field of the generator values at the split point. -/
def splitValues (i : Fin (Module.finrank ℤ U)) : K :=
  algebraMap k K (C.point k A.split (A.T.equiv (X i)))

/-- The auxiliary generator values in the residue field. -/
def auxValues (i : Fin (Module.finrank ℤ U)) : K := A.aux.value (A.T.equiv (X i))

omit [Finite k] [NeZero n] in
theorem split_ne_zero : aeval A.splitValues (C.ambientDiscriminant A.T) ≠ 0 := by
  let b := Algebra.ofId k K
  have he := comp_aeval_apply (fun i => C.point k A.split (A.T.equiv (X i))) b
    (C.ambientDiscriminant A.T)
  intro hz
  exact C.aeval_ambientDiscriminant_ne_zero A.T A.regular
    (b.injective (he.trans (hz.trans (map_zero b).symm)))

omit [Finite k] [NeZero n] in
theorem aux_ne_zero : aeval A.auxValues (C.ambientDiscriminant A.T) ≠ 0 := by
  intro hz
  have he := comp_aeval_apply A.auxValues (IsScalarTower.toAlgHom k K L)
    (C.ambientDiscriminant A.T)
  have hi : (fun i => IsScalarTower.toAlgHom k K L (A.auxValues i)) =
      fun i => C.point k A.aux.vector (A.T.equiv (X i)) :=
    funext fun i => A.aux.image _
  rw [hz, map_zero, hi] at he
  exact C.aeval_ambientDiscriminant_ne_zero A.T A.aux.regular he.symm

/-- Uniformly in the twisted jet, interpolation with both split-fibre prescriptions
and ambient regularity everywhere else on the two marked fibres. -/
theorem eventually_regularSections (N : ℕ) (h : C.MatchesAction ρ δ) (hn : 1 < n)
    (hd : 2 < Module.finrank k K) (hq : n * Nat.card D.I < Nat.card k) :
    ∀ᶠ m : ℕ in atTop, ∀ (v : Fin (N+1) → I → K), TwistedJet A.T δ (P.multiplier true) v →
      ∃ x, P.OpenSections A.T δ m (C.ambientDiscriminant A.T) v A.splitValues A.auxValues x := by
  filter_upwards [P.eventually_openSections N A.linear hn hd] with m hm v hv
  have hf : C.ambientDiscriminant A.T ≠ 0 := by
    intro he
    exact A.aux_ne_zero (by rw [he, map_zero])
  apply hm _ hf (lt_of_le_of_lt (Nat.mul_le_mul_left n (C.totalDegree_ambientDiscriminant A.T)) hq)
    _ _ _ hv
  · exact twistedJet_one (fun _ : Fin 1 => fun i => C.point k A.split (A.T.equiv (X i)))
  · exact (inOpen_ambientDiscriminant_iff A.T h _).mpr A.split_ne_zero
  · exact (inOpen_ambientDiscriminant_iff A.T h _).mpr A.aux_ne_zero

end RegularData
end Langlands.Endoscopy.Weighted.DiagonalPencil
