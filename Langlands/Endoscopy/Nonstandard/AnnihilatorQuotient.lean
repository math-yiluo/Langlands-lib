import Langlands.Endoscopy.Nonstandard.AnnihilatorIndex
import Langlands.Group.CharacterAnnihilatorTransport
import Langlands.Topology.ComplexCharacterExtension
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Restriction to the quotient of two nested lattices -/

namespace Langlands.Endoscopy.Nonstandard

open Multiplicative

variable {X : Type*} [AddCommGroup X] {A B : AddSubgroup X}

private theorem quotient_character_ext {S : AddSubgroup X} {χ ψ : TorusPoints (X ⧸ S)}
    (h : ∀ x : X, χ (ofAdd (QuotientAddGroup.mk x)) = ψ (ofAdd (QuotientAddGroup.mk x))) :
    χ = ψ := by
  apply MonoidHom.ext
  intro q
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective q.toAdd
  simpa only [hx, ofAdd_toAdd] using h x

/-- Restrict to `B` and descend through the subgroup coming from `A`. -/
private def restrictToQuotient (A B : AddSubgroup X) :
    latticeAnnihilator A →* TorusPoints (B ⧸ A.addSubgroupOf B) where
  toFun t := (QuotientAddGroup.lift (A.addSubgroupOf B)
    (t.val.toAdditiveRight.comp B.subtype)
    (fun x hx => t.property (ofAdd x.val) hx)).toMultiplicativeLeft
  map_one' := quotient_character_ext fun _ => rfl
  map_mul' _ _ := quotient_character_ext fun _ => rfl

private theorem restrictToQuotient_ker (A B : AddSubgroup X) :
    (restrictToQuotient A B).ker = (latticeAnnihilator B).subgroupOf (latticeAnnihilator A) := by
  apply Subgroup.ext
  intro t
  rw [MonoidHom.mem_ker]
  constructor
  · intro h x hx
    exact DFunLike.congr_fun h (ofAdd (QuotientAddGroup.mk (⟨x.toAdd, hx⟩ : B)))
  · intro h
    exact quotient_character_ext fun b => h (ofAdd b.val) b.property

private theorem restrictToQuotient_surjective (hAB : A ≤ B) :
    Function.Surjective (restrictToQuotient A B) := by
  intro χ
  let π := (QuotientAddGroup.mk' (A.addSubgroupOf B)).toMultiplicative
  have hinj : Function.Injective B.subtype.toMultiplicative :=
    fun _ _ h => ofAdd.injective (Subtype.ext (ofAdd.injective h))
  obtain ⟨t, ht⟩ := Topology.exists_complex_character_extension B.subtype.toMultiplicative
    hinj (χ.comp π)
  have eval (b : B) : t (ofAdd b.val) = χ (ofAdd (QuotientAddGroup.mk b)) :=
    DFunLike.congr_fun ht (ofAdd b)
  have htA : t ∈ latticeAnnihilator A := by
    intro x hx
    let b : B := ⟨x.toAdd, hAB hx⟩
    have hb : (QuotientAddGroup.mk b : B ⧸ A.addSubgroupOf B) = 0 :=
      (QuotientAddGroup.eq_zero_iff b).mpr hx
    exact (eval b).trans (by rw [hb, ofAdd_zero, map_one])
  exact ⟨⟨t, htA⟩, quotient_character_ext eval⟩

/-- Restriction identifies the quotient of annihilators with the complex dual of `B/A`,
so the index of the annihilators in reverse order equals the original index. -/
theorem annihilatorQuotient (X : Type*) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] :
    AnnihilatorQuotientStatement X := by
  intro A B hAB hfin K L Q
  have hLK : L ≤ K := fun _ ht x hx => ht x (hAB hx)
  let e := HarishChandraSchwartz.quotientMulEquivOfKer (restrictToQuotient A B)
    (restrictToQuotient_surjective hAB) (restrictToQuotient_ker A B)
  have hK : L.relIndex K = Nat.card (TorusPoints Q) := Nat.card_congr e.toEquiv
  have hQ : Nat.card (TorusPoints Q) = A.relIndex B :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative Q) ℂ
  refine ⟨hLK, ⟨?_⟩, ⟨e, fun _ _ => rfl⟩, hK, hQ⟩
  rw [hK, hQ]
  exact hfin.relIndex_ne_zero

end Langlands.Endoscopy.Nonstandard
