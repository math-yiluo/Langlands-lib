import Langlands.Representation.RealReductive.CayleyEraseRoot
import Langlands.Representation.RealReductive.CayleySignDual

/-! # Removing the support hypothesis from the sign criterion -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair.RelativeCorootFamily
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ}
  {S : ParabolicPair R} (F : S.RelativeCorootFamily (n+1)) (i : Fin (n+1))
set_option maxHeartbeats 2000000

/-- Separate one coordinate of a realized sign vector from the others. -/
def splitSign : F.signSpace →ₗ[ZMod 2] ZMod 2 × (F.eraseRoot i).signSpace where
  toFun x := (x.val i, ⟨fun j => x.val (i.succAbove j),by
    obtain ⟨b,hb⟩ : Multiplicative.ofAdd x.val ∈ F.compactSigns.range := x.property
    refine ⟨b,Multiplicative.toAdd.injective ?_⟩
    funext j
    exact congrArg (fun a : Multiplicative (Fin (n+1) → ZMod 2) => Multiplicative.toAdd a (i.succAbove j)) hb⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem splitSign_injective : Function.Injective (F.splitSign i) := by
  intro x y e
  apply Subtype.ext
  funext k
  by_cases hk : k = i
  · subst k
    exact congrArg Prod.fst e
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hk
    exact congrArg (fun z => z.2.val j) e

theorem splitSign_surjective (hi : Pi.single i 1 ∈ F.signSpace) :
    Function.Surjective (F.splitSign i) := by
  rintro ⟨z,y⟩
  obtain ⟨b,hb⟩ : Multiplicative.ofAdd y.val ∈ (F.eraseRoot i).compactSigns.range := y.property
  let t := (F.compactSigns b).toAdd
  have ht : t ∈ F.signSpace := show Multiplicative.ofAdd t ∈ F.compactSigns.range from ⟨b,rfl⟩
  refine ⟨⟨t + (z - t i) • Pi.single i 1,
    F.signSpace.add_mem ht (F.signSpace.smul_mem _ hi)⟩, Prod.ext ?_ (Subtype.ext ?_)⟩
  · change (t + (z - t i) • Pi.single i 1 : Fin (n+1) → ZMod 2) i = z
    simp
  · funext j
    change (t + (z - t i) • Pi.single i 1 : Fin (n+1) → ZMod 2) (i.succAbove j) = y.val j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (i.succAbove_ne j),
      smul_zero, add_zero]
    exact congrArg (fun a : Multiplicative (Fin n → ZMod 2) => Multiplicative.toAdd a j) hb

/-- A realized single flip contributes one independent binary coordinate. -/
theorem card_signSpace_eraseRoot (hi : Pi.single i 1 ∈ F.signSpace) :
    Nat.card F.signSpace = 2 * Nat.card (F.eraseRoot i).signSpace := by
  rw [Nat.card_congr (Equiv.ofBijective (F.splitSign i)
    ⟨F.splitSign_injective i,F.splitSign_surjective i hi⟩), Nat.card_prod, Nat.card_zmod]

theorem card_signDual_eraseRoot (hi : Pi.single i 1 ∈ F.signSpace) :
    Nat.card (F.eraseRoot i).signDual = Nat.card F.signDual := by
  have h := F.card_signDual_mul_card_compactSigns
  have h' := (F.eraseRoot i).card_signDual_mul_card_compactSigns
  change Nat.card F.signDual * Nat.card F.signSpace = 2 ^ (n+1) at h
  change Nat.card (F.eraseRoot i).signDual * Nat.card (F.eraseRoot i).signSpace = 2 ^ n at h'
  rw [F.card_signSpace_eraseRoot i hi, mul_left_comm, pow_succ', Nat.mul_right_inj (by decide : (2 : ℕ) ≠ 0)] at h
  apply mul_right_cancel₀ (show Nat.card (F.eraseRoot i).signSpace ≠ 0 from Nat.card_pos.ne')
  exact h'.trans h.symm

/-- A commutant bound by the binary annihilator suffices for the transformed
Hilbert decomposition, with no separate condition on its support. -/
theorem hasCayleyDecomposition_of_signDual {n : ℕ} (F : S.RelativeCorootFamily n)
    (ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)
    (hR : R.IsConnectedRealPoints) (hd : S.zeroLevi.IsIrreducibleDiscreteSeries ρ)
    (hν : ∀ X, (ν X).re = 0) (hv : F.HasRelativeParity ρ)
    (hx : S.zeroLevi.HasSeriesVector ρ ((F.X : R.lieAlgebra) : A))
    (hn : ∀ i, ν ((F.C i).corootInSplitPart S F.hS) = 0)
    (hb : Module.finrank ℂ (S.normalizedInduction ρ ν).commutant ≤ Nat.card F.signDual) :
    S.HasCayleyDecomposition ρ ν := by
  induction n with
  | zero =>
    exact F.hasCayleyDecomposition_of_supported_signDual ρ ν hR hd hν hv hx hn
      (fun i => Fin.elim0 i) hb
  | succ n ih =>
    by_cases h : ∀ i, Pi.single i 1 ∉ F.signSpace
    · exact F.hasCayleyDecomposition_of_supported_signDual ρ ν hR hd hν hv hx hn
        (F.noSingleFlip_iff_signDual.mp (F.noSingleFlip_iff.mpr h)) hb
    push Not at h
    obtain ⟨i,hi⟩ := h
    apply ih (F.eraseRoot i) (F.hasRelativeParity_eraseRoot i hv) hx (fun j => hn (i.succAbove j))
    rw [F.card_signDual_eraseRoot i hi]
    exact hb

end Langlands.RealReductive.ParabolicPair.RelativeCorootFamily
