import Langlands.Representation.RealReductive.CayleySignImage
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness

/-! # Binary linear forms on the signs of the compact Cartan -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair.RelativeCorootFamily
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
open private unitary_of_zeroLevi_discreteSeries from
  Langlands.Representation.RealReductive.ComponentInductionSum
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ}
  {S : ParabolicPair R} (F : S.RelativeCorootFamily n)
set_option maxHeartbeats 2000000

/-- Linear forms that vanish on all realized sign changes. -/
def signDual : Subspace (ZMod 2) (Module.Dual (ZMod 2) (Fin n → ZMod 2)) :=
  F.signSpace.dualAnnihilator

theorem mem_signDual_iff (L : Module.Dual (ZMod 2) (Fin n → ZMod 2)) :
    L ∈ F.signDual ↔ ∀ b, L (F.compactSigns b).toAdd = 0 := by
  rw [signDual,Submodule.mem_dualAnnihilator]
  constructor
  · exact fun h b => h _ (show Multiplicative.ofAdd (F.compactSigns b).toAdd ∈
      F.compactSigns.range from ⟨b,rfl⟩)
  · intro h s hs
    obtain ⟨b,hb⟩ : Multiplicative.ofAdd s ∈ F.compactSigns.range := hs
    have he := h b
    rw [hb] at he
    exact he

theorem singleFlip_iff (i : Fin n) : (∃ g, F.IsSingleFlip i g) ↔
    ∀ L : F.signDual, L.val (Pi.single i 1) = 0 := by
  simp only [← F.realizesSigns_single_iff, ← F.mem_signSpace_iff, signDual, Subtype.forall]
  exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff F.signSpace _).symm

theorem noSingleFlip_iff_signDual : (∀ i g, ¬ F.IsSingleFlip i g) ↔
    ∀ i, ∃ L : F.signDual, L.val (Pi.single i 1) ≠ 0 := by
  simp only [← not_exists, F.singleFlip_iff, not_forall]

theorem card_signDual_mul_card_compactSigns :
    Nat.card F.signDual * Nat.card F.compactSigns.range = 2 ^ n := by
  change Nat.card F.signSpace.dualAnnihilator * Nat.card F.signSpace = 2 ^ n
  rw [mul_comm,Module.natCard_eq_pow_finrank (K := ZMod 2),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F.signSpace.dualAnnihilator),
    ← pow_add, Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_pi,
    Fintype.card_fin, Nat.card_zmod]

theorem card_signDual_pos : 0 < Nat.card F.signDual := by
  apply Nat.pos_of_ne_zero
  intro he
  have h := F.card_signDual_mul_card_compactSigns
  rw [he, zero_mul] at h
  exact (by positivity : 0 < (2 : ℕ) ^ n).ne h

theorem le_card_signDual_iff (d : ℕ) :
    d ≤ Nat.card F.signDual ↔ (d - 1) * Nat.card F.compactSigns.range < 2 ^ n := by
  rw [← F.card_signDual_mul_card_compactSigns, Nat.mul_lt_mul_right Nat.card_pos]
  have h := F.card_signDual_pos
  omega

/-- The annihilator both detects the excluded reflections and gives the
commutant bound in the decomposition criterion. The empty family is allowed. -/
theorem hasCayleyDecomposition_of_supported_signDual
    (ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)
    (hR : R.IsConnectedRealPoints) (hd : S.zeroLevi.IsIrreducibleDiscreteSeries ρ)
    (hν : ∀ X, (ν X).re = 0) (hv : F.HasRelativeParity ρ)
    (hx : S.zeroLevi.HasSeriesVector ρ ((F.X : R.lieAlgebra) : A))
    (hn : ∀ i, ν ((F.C i).corootInSplitPart S F.hS) = 0)
    (hs : ∀ i, ∃ L : F.signDual, L.val (Pi.single i 1) ≠ 0)
    (hb : Module.finrank ℂ (S.normalizedInduction ρ ν).commutant ≤ Nat.card F.signDual) :
    S.HasCayleyDecomposition ρ ν := by
  cases n with
  | zero =>
    have h1 : Nat.card F.signDual = 1 := by
      have h := F.card_signDual_mul_card_compactSigns
      rw [pow_zero] at h
      exact Nat.eq_one_of_dvd_one ⟨_,h.symm⟩
    rw [h1] at hb
    exact S.hasCayleyDecomposition_of_commutant_le_one ρ ν hR F.isCuspidal hd
      (unitary_of_zeroLevi_discreteSeries S ρ hd) hν hb
  | succ m =>
    obtain ⟨P,hp⟩ := S.exists_corootCoarsening F.hS F.α F.C
    exact F.hasCayleyDecomposition_of_compactSigns ρ ν P hp hR hd hν hv hx hn
      (F.noSingleFlip_iff_signDual.mpr hs) (.inr ((F.le_card_signDual_iff _).mp hb))

end Langlands.RealReductive.ParabolicPair.RelativeCorootFamily
