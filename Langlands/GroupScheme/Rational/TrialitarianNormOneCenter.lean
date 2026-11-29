import Langlands.FieldTheory.AbsoluteGaloisOrbitField
import Langlands.GroupScheme.Rational.KleinFourCenterKernelModel
import Langlands.GroupScheme.SimplyConnected.CenterCharacterCartan
import Langlands.GroupScheme.SimplyConnected.CenterOrbitCharacters
import Langlands.GroupScheme.SimplyConnected.TypeD4LeafCharacterStabilizer
import Langlands.LinearAlgebra.ClassicalCartanDeterminants

/-! # The full centre of a trialitarian group from the cubic field of a leaf -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.AbsoluteGalois
open scoped BigOperators

namespace Langlands.GroupScheme.TitsIndexData

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G)
  (e : d.Vertex ≃ Fin 4) (hD : ∀ a b, d.cartan a b = CartanMatrix.D 4 (e a) (e b))
  (hsc : IsSimplyConnected G)

local notation "Ω" => SeparableClosure F
local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F Ω)
local notation "C" => characterLattice (Functor.obj (BC) d.toralCenter.group)

include hD hsc

private theorem centerFundamentalCharacter_D4_small_relations :
    d.centerFundamentalCharacter hsc (e.symm 1) = 0 ∧
      ∀ a : d.Vertex, (2 : ℤ) • d.centerFundamentalCharacter hsc a = 0 := by
  classical
  let x (i : Fin 4) := d.centerFundamentalCharacter hsc (e.symm i)
  have hrow (i : Fin 4) : (∑ j, (CartanMatrix.D 4 i j) • x j) = 0 := by
    have h := d.centerCharacter_cartan_relation hsc (e.symm i)
    rw [← (Fintype.sum_equiv e.symm
      (fun j => CartanMatrix.D 4 i j • x j)
      (fun a => d.cartan (e.symm i) a • d.centerFundamentalCharacter hsc a)
      (fun j => by rw [hD, e.apply_symm_apply, e.apply_symm_apply]))] at h
    exact h
  have h0 : (2 : ℤ) • x 0 - x 1 = 0 := by
    simpa [Fin.sum_univ_four, CartanMatrix.D, sub_eq_add_neg] using hrow 0
  have h1 : (2 : ℤ) • x 1 - (x 0 + x 2 + x 3) = 0 := by
    have h := hrow 1
    simp [Fin.sum_univ_four, CartanMatrix.D] at h
    calc
      _ = -x 0 + (2 : ℤ) • x 1 + -x 2 + -x 3 := by abel
      _ = 0 := h
  have h2 : (2 : ℤ) • x 2 - x 1 = 0 := by
    simpa [Fin.sum_univ_four, CartanMatrix.D, sub_eq_add_neg, add_comm] using hrow 2
  have h3 : (2 : ℤ) • x 3 - x 1 = 0 := by
    simpa [Fin.sum_univ_four, CartanMatrix.D, sub_eq_add_neg, add_comm] using hrow 3
  have hsum : x 0 + x 2 + x 3 = 0 := d.centerFundamentalCharacter_D4_leaf_sum_eq_zero hsc e hD
  have hc₂ : (2 : ℤ) • x 1 = 0 := by rwa [hsum, sub_zero] at h1
  have hc₃ : x 1 + x 1 + x 1 = 0 := by
    have h := congrArg (fun a : C => (2 : ℤ) • a) hsum
    simpa only [smul_add, smul_zero, sub_eq_zero.mp h0, sub_eq_zero.mp h2, sub_eq_zero.mp h3] using h
  have hc : x 1 = 0 := by
    rw [two_zsmul] at hc₂
    rwa [hc₂, zero_add] at hc₃
  have hb (i : Fin 4) : (2 : ℤ) • x i = 0 := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    · exact (sub_eq_zero.mp h0).trans hc
    · exact hc₂
    · exact (sub_eq_zero.mp h2).trans hc
    · exact (sub_eq_zero.mp h3).trans hc
  exact ⟨hc, fun a => by simpa only [x, Equiv.symm_apply_apply] using hb (e a)⟩

/-- Each leaf of the numbered D4 diagram has a nonzero full-centre character. -/
theorem centerFundamentalCharacter_D4_leaf_ne_zero
    (a : d.Vertex) (ha : e a ≠ 1) : d.centerFundamentalCharacter hsc a ≠ 0 := by
  let x (i : Fin 4) := d.centerFundamentalCharacter hsc (e.symm i)
  obtain ⟨_, hp⟩ := d.centerFundamentalCharacter_D4_small_relations e hD hsc
  have hsum : x 0 + x 2 + x 3 = 0 := d.centerFundamentalCharacter_D4_leaf_sum_eq_zero hsc e hD
  have hdistinct {i j : Fin 4} (hi : i ≠ 1) (hj : j ≠ 1) (hij : i ≠ j) :
      x i + x j ≠ 0 := by
    intro hz
    have h₂ : x j + x j = 0 := by
      simpa only [x, two_zsmul] using hp (e.symm j)
    have he : x i = x j := calc
      x i = x i + (x j + x j) := by rw [h₂, add_zero]
      _ = (x i + x j) + x j := (add_assoc _ _ _).symm
      _ = x j := by rw [hz, zero_add]
    exact hij (e.symm.injective ((d.centerFundamentalCharacter_D4_leaf_eq_iff hsc e hD
      (e.symm i) (e.symm j) (by simpa using hi) (by simpa using hj)).mp he))
  have hcases : e a = 0 ∨ e a = 2 ∨ e a = 3 := by omega
  intro hz
  rcases hcases with hi | hi | hi
  · have hzero : x 0 = 0 := by simpa only [← hi, x, Equiv.symm_apply_apply] using hz
    exact hdistinct (i := 2) (j := 3) (by decide) (by decide) (by decide)
      (by simpa only [hzero, zero_add] using hsum)
  · have hzero : x 2 = 0 := by simpa only [← hi, x, Equiv.symm_apply_apply] using hz
    exact hdistinct (i := 0) (j := 3) (by decide) (by decide) (by decide)
      (by simpa only [hzero, add_zero] using hsum)
  · have hzero : x 3 = 0 := by simpa only [← hi, x, Equiv.symm_apply_apply] using hz
    exact hdistinct (i := 0) (j := 2) (by decide) (by decide) (by decide)
      (by simpa only [hzero, add_zero] using hsum)

/-- When the leaves are transitive, every invariant full-centre character is zero. -/
theorem eq_zero_of_centerCharacter_fixed_D4_no_fixed_leaf
    (hno : ∀ a : d.Vertex, e a ≠ 1 → ∃ σ : Ω ≃ₐ[F] Ω, d.star σ a ≠ a)
    (χ : C) (hχ : ∀ σ : Ω ≃ₐ[F] Ω,
      characterLattice.galoisRepresentation F Ω d.toralCenter.group σ χ = χ) : χ = 0 := by
  classical
  obtain ⟨hc, _⟩ := d.centerFundamentalCharacter_D4_small_relations e hD hsc
  have hcard : Nat.card C = 4 := by
    rw [d.natCard_centerCharacter_eq_cartanDet hsc e _ hD, Langlands.LinearAlgebra.cartan_D_det (by decide : 3 ≤ 4)]
    decide
  let : Finite C := Nat.finite_of_card_ne_zero (hcard.trans_ne (by decide))
  let : Fintype C := Fintype.ofFinite _
  let : Fintype d.Vertex := Fintype.ofFinite _
  have hfun : Function.Injective (d.centerFundamentalCharacter hsc) := by
    intro a b hab
    by_cases ha : e a = 1
    · have ha' : a = e.symm 1 := by apply e.injective; simpa using ha
      subst a
      rw [hc] at hab
      by_contra h
      exact d.centerFundamentalCharacter_D4_leaf_ne_zero e hD hsc b
        (fun hb => h (e.injective (by simpa using hb.symm))) hab.symm
    · by_cases hb : e b = 1
      · have hb' : b = e.symm 1 := by apply e.injective; simpa using hb
        subst b
        rw [hc] at hab
        exact False.elim (d.centerFundamentalCharacter_D4_leaf_ne_zero e hD hsc a ha hab)
      · exact (d.centerFundamentalCharacter_D4_leaf_eq_iff hsc e hD a b ha hb).mp hab
  have hcards : Fintype.card d.Vertex = Fintype.card C := by
    exact (Fintype.card_congr e).trans ((Fintype.card_fin 4).trans
      (hcard.symm.trans Nat.card_eq_fintype_card))
  obtain ⟨a, rfl⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hfun, hcards⟩).2 χ
  have hfix (σ : Ω ≃ₐ[F] Ω) : d.star σ a = a :=
    hfun ((d.centerFundamentalCharacter_galois hsc σ a).symm.trans (hχ σ))
  have ha : e a = 1 := by
    by_contra hn
    obtain ⟨σ, hs⟩ := hno a hn
    exact hs (hfix σ)
  rw [show a = e.symm 1 from e.injective (ha.trans (e.apply_symm_apply 1).symm), hc]

/-- The full centre has the norm-one two-torsion model in the cubic field of
any leaf of the trialitarian diagram. -/
theorem nonempty_centerIsoNormOneTorsion_of_D4_no_fixed_leaf
    (hno : ∀ a : d.Vertex, e a ≠ 1 → ∃ σ : Ω ≃ₐ[F] Ω, d.star σ a ≠ a)
    (a : d.Vertex) (ha : e a ≠ 1) [FiniteDimensional F (d.starVertexField a)] :
    Nonempty (d.toralCenter.group.toGrp ≅ WeilGm.normOneTorsion F (d.starVertexField a) 2) := by
  classical
  let Γ := Ω ≃ₐ[F] Ω
  let : MulAction Γ d.Vertex :=
    { smul := d.star
      one_smul := d.star_one
      mul_smul := d.star_mul }
  have hopen : IsOpen (MulAction.stabilizer Γ a : Set Γ) := d.starVertexStabilizer_isOpen a
  let B := d.starVertexField a
  let φ : (B →ₐ[F] Ω) ≃ MulAction.orbit Γ a := orbitFieldEmbeddingEquiv a hopen
  have hnot : ¬ ∃ b : d.Vertex, e b ≠ 1 ∧ ∀ σ : Γ, d.star σ b = b := by
    rintro ⟨b, hb, hfix⟩
    obtain ⟨σ, hσ⟩ := hno b hb
    exact hσ (hfix σ)
  have hB := d.finrank_starVertexField_of_D4_no_fixed_leaf e hD hnot a ha
  have horbit (b : d.Vertex) : b ∈ MulAction.orbit Γ a ↔ e b ≠ 1 := by
    rw [MulAction.mem_orbit_iff]
    change (∃ σ : Γ, d.star σ a = b) ↔ e b ≠ 1
    have h := d.starOrbitVertices_eq_D4_leaves_of_no_fixed_leaf e hD hnot a ha
    rw [← d.mem_starOrbitVertices, h]
    simp only [Finset.mem_insert, Finset.mem_singleton, ← Equiv.apply_eq_iff_eq e,
      Equiv.apply_symm_apply]
    have hb := (e b).isLt
    omega
  let w (t : B →ₐ[F] Ω) : C := d.centerFundamentalCharacter hsc (φ t).val
  obtain ⟨hc, hpow⟩ := d.centerFundamentalCharacter_D4_small_relations e hD hsc
  have hw (σ : Γ) (t : B →ₐ[F] Ω) : w (σ.toAlgHom.comp t) =
      characterLattice.galoisRepresentation F Ω d.toralCenter.group σ (w t) := by
    dsimp only [w]
    rw [d.centerFundamentalCharacter_galois]
    exact congrArg (d.centerFundamentalCharacter hsc) (orbitFieldEmbeddingEquiv_comp a hopen σ t)
  let t₀ := φ.symm ⟨e.symm 0, (horbit _).mpr (by simp)⟩
  let t₂ := φ.symm ⟨e.symm 2, (horbit _).mpr (by simp)⟩
  let t₃ := φ.symm ⟨e.symm 3, (horbit _).mpr (by simp)⟩
  have ht₀ : (φ t₀).val = e.symm 0 := congrArg Subtype.val (φ.apply_symm_apply _)
  have ht₂ : (φ t₂).val = e.symm 2 := congrArg Subtype.val (φ.apply_symm_apply _)
  have ht₃ : (φ t₃).val = e.symm 3 := congrArg Subtype.val (φ.apply_symm_apply _)
  have hn₀₂ : t₀ ≠ t₂ := by
    intro h
    have hy := ht₀.symm.trans ((congrArg (fun y => (φ y).val) h).trans ht₂)
    exact (by decide : (0 : Fin 4) ≠ 2) (e.symm.injective hy)
  have hn₀₃ : t₀ ≠ t₃ := by
    intro h
    have hy := ht₀.symm.trans ((congrArg (fun y => (φ y).val) h).trans ht₃)
    exact (by decide : (0 : Fin 4) ≠ 3) (e.symm.injective hy)
  have hn₂₃ : t₂ ≠ t₃ := by
    intro h
    have hy := ht₂.symm.trans ((congrArg (fun y => (φ y).val) h).trans ht₃)
    exact (by decide : (2 : Fin 4) ≠ 3) (e.symm.injective hy)
  have hemb : Fintype.card (B →ₐ[F] Ω) = 3 :=
    (WeilGm.separableEmbedding_card F B Ω (WeilGm.separable_minpoly_splits F B Ω)).trans hB
  have hsum : ∑ t, w t = 0 := by
    have hall : ({t₀, t₂, t₃} : Finset (B →ₐ[F] Ω)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hn₀₂, hn₀₃]), Finset.card_pair hn₂₃, hemb]
    rw [← hall, Finset.sum_insert (by simp [hn₀₂, hn₀₃]), Finset.sum_pair hn₂₃]
    simpa [w, ht₀, ht₂, ht₃, add_assoc] using d.centerFundamentalCharacter_D4_leaf_sum_eq_zero hsc e hD
  have hsurj : Function.Surjective (integralCharacterCombination w) := by
    let W := integralCharacterCombination w
    apply LinearMap.range_eq_top.mp
    apply top_unique
    intro χ _
    obtain ⟨c, rfl⟩ := d.exists_centerCharacter_sum_fundamental hsc χ
    apply Submodule.sum_mem
    intro b _
    apply Submodule.smul_mem
    by_cases hb : e b = 1
    · rw [show b = e.symm 1 from e.injective (hb.trans (e.apply_symm_apply 1).symm), hc]
      exact W.range.zero_mem
    · let y := φ.symm ⟨b, (horbit b).mpr hb⟩
      refine ⟨Pi.single y 1, ?_⟩
      rw [integralCharacterCombination_single]
      exact congrArg (d.centerFundamentalCharacter hsc) (congrArg Subtype.val (φ.apply_symm_apply _))
  have hcard : Nat.card C = 2 ^ (Module.finrank F B - 1) := by
    rw [d.natCard_centerCharacter_eq_cartanDet hsc e _ hD,
      Langlands.LinearAlgebra.cartan_D_det (by decide : 3 ≤ 4), hB]
    decide
  exact ⟨WeilGm.isoNormOneTorsion_of_characters F B d.toralCenter_isMultiplicativeType
    (by decide) w (fun t => hpow (φ t).val) hw hsum hsurj hcard⟩

end Langlands.GroupScheme.TitsIndexData
