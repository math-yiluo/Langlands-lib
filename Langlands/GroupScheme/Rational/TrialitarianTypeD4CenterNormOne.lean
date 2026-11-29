import Langlands.GroupScheme.Rational.CyclicCenterKernelModel
import Langlands.GroupScheme.SimplyConnected.CenterCharacterCartan
import Langlands.GroupScheme.SimplyConnected.CenterOrbitCharacters
import Langlands.GroupScheme.SimplyConnected.TypeD4LeafCharacterStabilizer
import Langlands.LinearAlgebra.ClassicalCartanDeterminants

/-! # The norm-one center of a trialitarian group of type D4 -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.AbsoluteGalois
open Langlands.LinearAlgebra

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private theorem exhaust_of_nonzero_triple {X : Type u} [AddCommGroup X]
    (hcard : Nat.card X = 4) (w : Fin 3 → X) (hinj : Function.Injective w)
    (hnz : ∀ i, w i ≠ 0) (x : X) : x = 0 ∨ ∃ i, w i = x := by
  have : Finite X := Nat.finite_of_card_ne_zero (hcard.trans_ne (by decide))
  let f : Fin 4 → X := Fin.cases 0 w
  have hf : Function.Injective f := by
    intro i j h
    refine Fin.cases ?_ (fun i' => ?_) i h
    · refine Fin.cases (fun _ => rfl) (fun j' hj => ?_) j
      exact (hnz j' hj.symm).elim
    · refine Fin.cases (fun hi => ?_) (fun j' h' => ?_) j
      · exact (hnz i' hi).elim
      · exact congrArg Fin.succ (hinj h')
  obtain ⟨i, hi⟩ := (hf.bijective_of_nat_card_le (by simp [hcard])).surjective x
  exact Fin.cases (fun h => Or.inl h.symm) (fun j h => Or.inr ⟨j, h⟩) i hi

private theorem two_zsmul_eq_zero_of_nonzero_triple {X : Type u} [AddCommGroup X]
    (hcard : Nat.card X = 4) (w : Fin 3 → X) (hinj : Function.Injective w)
    (hnz : ∀ i, w i ≠ 0) (hsum : ∑ i, w i = 0) (x : X) : (2 : ℤ) • x = 0 := by
  obtain rfl | ⟨i, rfl⟩ := exhaust_of_nonzero_triple hcard w hinj hnz x
  · simp
  obtain hz | ⟨j, hj⟩ := exhaust_of_nonzero_triple hcard w hinj hnz (-w i)
  · exact (hnz i (neg_eq_zero.mp hz)).elim
  by_cases heq : j = i
  · rw [heq] at hj
    rw [two_zsmul, ← neg_eq_iff_add_eq_zero]
    exact hj.symm
  have hij : i ≠ j := fun h => heq h.symm
  have hex : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    have hlt : ({i, j} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
      rw [Finset.card_pair hij]
      decide
    simpa using Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨k, hki, hkj⟩ := hex
  have hk : k ∉ ({i, j} : Finset (Fin 3)) := by simp [hki, hkj]
  have hall : insert k ({i, j} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem hk, Finset.card_pair hij]
    decide
  rw [← hall, Finset.sum_insert hk, Finset.sum_pair hij, hj, add_neg_cancel, add_zero] at hsum
  exact (hnz k hsum).elim

attribute [local instance] characterLattice.absoluteMulAction

section Group

variable {F : Type u} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G)

local notation "E" => SeparableClosure F
local notation "Γ" => (E ≃ₐ[F] E)
local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F E)

/-- The full center of actual trialitarian D4 is the two-torsion of a norm-one torus
over the cubic field of a leaf character. -/
theorem TitsIndexData.exists_cubic_centerNormOne_of_typeD4
    (hsc : IsSimplyConnected G) (e : d.Vertex ≃ Fin 4)
    (hD : ∀ a b, d.cartan a b = CartanMatrix.D 4 (e a) (e b))
    (hno : ¬ ∃ a : d.Vertex, e a ≠ 1 ∧ ∀ σ : Γ, d.star σ a = a)
    {Z : GroupScheme (Spec (CommRingCat.of F))} {i : Z ⟶ G}
    (hi : IsSchemeTheoreticCenter i) :
    ∃ (B : IntermediateField F E) (_ : FiniteDimensional F B), Module.finrank F B = 3 ∧
      Nonempty (Z ≅ WeilGm.normOneTorsion F B 2) := by
  classical
  let C := d.toralCenter.group
  let X := characterLattice ((BC).obj C)
  let ρ := characterLattice.galoisRepresentation F E C
  let χ : d.Vertex → X := d.centerFundamentalCharacter hsc
  let leaf : Fin 3 → Fin 4 := ![0, 2, 3]
  have hleaf : Function.Injective leaf := by decide
  have hnot (j : Fin 3) : leaf j ≠ 1 := by fin_cases j <;> decide
  let a := e.symm 0
  let x := χ a
  let w (j : Fin 3) := χ (e.symm (leaf j))
  have hχinj : Function.Injective w := by
    intro j l h
    apply hleaf
    exact e.symm.injective ((d.centerFundamentalCharacter_D4_leaf_eq_iff
      hsc e hD _ _ (by simpa using hnot j) (by simpa using hnot l)).mp h)
  have hχcov (σ : Γ) (b : d.Vertex) : ρ σ (χ b) = χ (d.star σ b) :=
    d.centerFundamentalCharacter_galois hsc σ b
  have htrans (j : Fin 3) : ∃ σ : Γ, d.star σ a = e.symm (leaf j) :=
    d.star_transitive_on_D4_leaves_of_no_fixed_leaf e hD hno a _ (by simp [a])
      (by simpa using hnot j)
  have hx : x ≠ 0 := by
    intro h
    obtain ⟨σ, hσ⟩ := htrans 1
    have hz : w 1 = 0 := by
      change χ (e.symm (leaf 1)) = 0
      rw [← hσ, ← hχcov, show χ a = 0 from h, map_zero]
    exact (by decide : (0 : Fin 3) ≠ 1) (hχinj (h.trans hz.symm))
  have hχnz (j : Fin 3) : w j ≠ 0 := by
    obtain ⟨σ, hσ⟩ := htrans j
    intro h
    have hz : ρ σ x = 0 := by rw [hχcov, hσ]; exact h
    have h' := congrArg (ρ σ⁻¹) hz
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_zero] at h'
    exact hx h'
  have hsum : ∑ j, w j = 0 := by
    rw [Fin.sum_univ_three]
    exact d.centerFundamentalCharacter_D4_leaf_sum_eq_zero hsc e hD
  have hcard : Nat.card X = 4 := by
    have hc := d.natCard_centerCharacter_eq_cartanDet hsc e (CartanMatrix.D 4) hD
    rw [cartan_D_det (by decide : 3 ≤ 4)] at hc
    exact hc
  let Y := MulAction.orbit Γ x
  let orbitVertex (j : Fin 3) : Y := ⟨w j, by
    obtain ⟨σ, hσ⟩ := htrans j
    exact MulAction.mem_orbit_iff.mpr ⟨σ, by
      change ρ σ (χ a) = w j
      rw [hχcov, hσ]⟩⟩
  have hsurj : Function.Surjective orbitVertex := by
    intro y
    obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp y.property
    have hm : d.star σ a ∈ d.starOrbitVertices a :=
      (d.mem_starOrbitVertices a _).mpr ⟨σ, rfl⟩
    rw [d.starOrbitVertices_eq_D4_leaves_of_no_fixed_leaf e hD hno a (by simp [a])] at hm
    have hm' : d.star σ a = e.symm 0 ∨ d.star σ a = e.symm 2 ∨ d.star σ a = e.symm 3 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    rcases hm' with h | h | h
    · exact ⟨0, Subtype.ext ((congrArg χ h).symm.trans ((hχcov σ a).symm.trans hσ))⟩
    · exact ⟨1, Subtype.ext ((congrArg χ h).symm.trans ((hχcov σ a).symm.trans hσ))⟩
    · exact ⟨2, Subtype.ext ((congrArg χ h).symm.trans ((hχcov σ a).symm.trans hσ))⟩
  let enum := Equiv.ofBijective orbitVertex ⟨fun _ _ h => hχinj (congrArg Subtype.val h), hsurj⟩
  let B := orbitField (k := F) x
  have hopen := characterLattice.absoluteCharacterStabilizer_isOpen C d.toralCenter_isMultiplicativeType x
  have hB : Module.finrank F B = 3 := by
    rw [finrank_orbitField x hopen, ← Nat.card_congr enum]
    exact Nat.card_fin 3
  let : FiniteDimensional F B := Module.finite_of_finrank_eq_succ hB
  let emb := orbitFieldEmbeddingEquiv x hopen
  let value (t : B →ₐ[F] E) : X := (emb t).val
  have hcov (σ : Γ) (t : B →ₐ[F] E) : value (σ.toAlgHom.comp t) = ρ σ (value t) :=
    orbitFieldEmbeddingEquiv_comp x hopen σ t
  have hpow (t : B →ₐ[F] E) : (2 : ℤ) • value t = 0 :=
    two_zsmul_eq_zero_of_nonzero_triple hcard w hχinj hχnz hsum (value t)
  let pick := enum.trans emb.symm
  have hpick (j : Fin 3) : value (pick j) = w j :=
    congrArg Subtype.val (emb.apply_symm_apply (enum j))
  have hvsum : ∑ t, value t = 0 := by
    rw [← Equiv.sum_comp pick value]
    simpa only [hpick] using hsum
  have hvsurj : Function.Surjective (integralCharacterCombination value) := by
    intro z
    obtain rfl | ⟨j, rfl⟩ := exhaust_of_nonzero_triple hcard w hχinj hχnz z
    · exact ⟨0, map_zero _⟩
    · exact ⟨Pi.single (pick j) 1, (integralCharacterCombination_single value (pick j)).trans (hpick j)⟩
  have hnorm : Nat.card X = 2 ^ (Module.finrank F B - 1) := by
    rw [hcard, hB]
    decide
  exact ⟨B, inferInstance, hB, ⟨d.isoToralCenter hi ≪≫
    WeilGm.isoNormOneTorsion_of_characters F B d.toralCenter_isMultiplicativeType
      (by decide) value hpow hcov hvsum hvsurj hnorm⟩⟩

end Group

/-- The center of a simply connected group of type D4 with no leaf fixed by
the full star action is the two-torsion in the norm-one torus of a cubic field. -/
def TrialitarianTypeD4CenterNormOneStatement : Prop :=
  ∀ (F : Type u) [Field F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 4),
    IsSimplyConnected G →
    (∀ a b, d.cartan a b = CartanMatrix.D 4 (e a) (e b)) →
    (¬ ∃ a : d.Vertex, e a ≠ 1 ∧ ∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F,
      d.star σ a = a) →
    ∀ (Z : GroupScheme (Spec (CommRingCat.of F))) (i : Z ⟶ G), IsSchemeTheoreticCenter i →
      ∃ (B : IntermediateField F (SeparableClosure F)) (_ : FiniteDimensional F B),
        Module.finrank F B = 3 ∧ Nonempty (Z ≅ WeilGm.normOneTorsion F B 2)

theorem trialitarianTypeD4CenterNormOne : TrialitarianTypeD4CenterNormOneStatement.{u} :=
  fun _ _ _ _ _ d e hsc hD hno _ _ hi =>
    d.exists_cubic_centerNormOne_of_typeD4 hsc e hD hno hi

end Langlands.GroupScheme
