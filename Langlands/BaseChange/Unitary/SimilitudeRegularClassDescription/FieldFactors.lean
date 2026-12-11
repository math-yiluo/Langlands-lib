import Langlands.BaseChange.Unitary.SimilitudeRegularClasses
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-! # Field factors of a reduced Artinian ring and automorphisms

A reduced commutative Artinian ring is the product of its residue fields at the maximal ideals.
A ring automorphism `σ` permutes the maximal ideals by `𝔪 ↦ σ⁻¹(𝔪)` and induces isomorphisms of
the residue fields; in field coordinates `σ` becomes the corresponding action on the factors.
For an involutive `σ` the factors fixed by the permutation carry an involutive field
automorphism, which is quadratic with norm `x ↦ τ x * x` when it is not the identity, and the
exchanged factors admit prescribed products `σ(x) x`. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

universe u w

/-- An involutive field automorphism other than the identity has a quadratic fixed field,
and the field norm to it is `x ↦ τ x * x`. -/
theorem involution_fixedField_quadratic {K : Type w} [Field K] [CharZero K] (τ : K ≃+* K)
    (hinv : ∀ x, τ (τ x) = x) (hne : ∃ x, τ x ≠ x) :
    Module.finrank (fixedField τ) K = 2 ∧
      ∀ x : K, ((Algebra.norm (fixedField τ) x : fixedField τ) : K) = τ x * x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have hτ1 : τ ≠ 1 := fun h => hx₀ (by rw [h]; rfl)
  have hτ2 : τ ^ 2 = 1 := by
    ext x
    rw [pow_two]
    exact hinv x
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have horder : orderOf τ = 2 := orderOf_eq_prime hτ2 hτ1
  let G : Subgroup (K ≃+* K) := Subgroup.zpowers τ
  have hfin : Finite G := finite_zpowers.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, hτ2⟩)
  let : Fintype G := Fintype.ofFinite G
  have hcard : Fintype.card G = 2 := by
    rw [Fintype.card_eq_nat_card, Nat.card_zpowers, horder]
  have : FaithfulSMul G K := ⟨fun {g₁ g₂} h => Subtype.ext (RingEquiv.ext h)⟩
  have hsub : FixedPoints.subfield G K = fixedField τ := by
    ext x
    change (∀ g : G, g • x = x) ↔ τ x = x
    constructor
    · intro h
      exact h ⟨τ, Subgroup.mem_zpowers τ⟩
    · intro h g
      have hle : Subgroup.zpowers τ ≤ MulAction.stabilizer (K ≃+* K) x :=
        Subgroup.zpowers_le.mpr ((MulAction.mem_stabilizer_iff).mpr h)
      exact (MulAction.mem_stabilizer_iff).mp (hle g.2)
  have hfr : Module.finrank (fixedField τ) K = 2 := by
    have h := FixedPoints.finrank_eq_card G K
    rw [hsub, hcard] at h
    exact h
  refine ⟨hfr, fun x => ?_⟩
  have : FiniteDimensional (fixedField τ) K := Module.finite_of_finrank_eq_succ hfr
  have : Algebra.IsQuadraticExtension (fixedField τ) K := ⟨hfr⟩
  let t : K ≃ₐ[fixedField τ] K := AlgEquiv.ofRingEquiv (f := τ) fun y => y.2
  have ht : t ≠ 1 := fun h => hx₀ (congrArg (fun f : K ≃ₐ[fixedField τ] K => f x₀) h)
  have hcardAut : Fintype.card (K ≃ₐ[fixedField τ] K) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hfr]
  have huniv : (Finset.univ : Finset (K ≃ₐ[fixedField τ] K)) = {1, t} := by
    symm
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ, Finset.card_pair_eq_two_iff.mpr (Ne.symm ht), hcardAut]
  change algebraMap (fixedField τ) K (Algebra.norm (fixedField τ) x) = τ x * x
  rw [Algebra.norm_eq_prod_automorphisms, huniv, Finset.prod_pair (Ne.symm ht)]
  exact mul_comm _ _

namespace SimilitudeModel

namespace RegularFieldFactors

variable (A : Type u) [CommRing A] [IsArtinianRing A] [IsReduced A]

/-- An enumeration of the maximal ideals of a commutative Artinian ring. -/
abbrev maximalEnum : Fin (Nat.card (MaximalSpectrum A)) ≃ MaximalSpectrum A :=
  (Finite.equivFin (MaximalSpectrum A)).symm

/-- The residue field at an enumerated maximal ideal. -/
instance residueField_field (i : Fin (Nat.card (MaximalSpectrum A))) :
    Field (A ⧸ (maximalEnum A i).asIdeal) :=
  @Ideal.Quotient.field _ _ _ (maximalEnum A i).isMaximal

/-- A reduced commutative Artinian ring in the coordinates of its residue fields. -/
abbrev ofArtinian : RegularFieldFactors A where
  count := Nat.card (MaximalSpectrum A)
  fieldAt i := A ⧸ (maximalEnum A i).asIdeal
  isField i := residueField_field A i
  coordinates := (IsArtinianRing.equivPi A).toRingEquiv.trans
    (RingEquiv.piCongrLeft (fun I : MaximalSpectrum A => A ⧸ I.asIdeal) (maximalEnum A)).symm

variable {A}

theorem ofArtinian_coordinates (x : A) (i : Fin (ofArtinian A).count) :
    (ofArtinian A).coordinates x i = Ideal.Quotient.mk (maximalEnum A i).asIdeal x :=
  rfl

theorem ofArtinian_mk_surjective (i : Fin (ofArtinian A).count) (y : (ofArtinian A).fieldAt i) :
    ∃ a : A, Ideal.Quotient.mk (maximalEnum A i).asIdeal a = y :=
  Ideal.Quotient.mk_surjective y

theorem ofArtinian_cast_mk {i j : Fin (ofArtinian A).count} (h : i = j) (a : A) :
    RingEquiv.cast (R := (ofArtinian A).fieldAt) h
        (Ideal.Quotient.mk (maximalEnum A i).asIdeal a) =
      Ideal.Quotient.mk (maximalEnum A j).asIdeal a := by
  subst h
  rfl

/-- Pulling back maximal ideals along a ring automorphism. -/
def maximalComap (σ : A ≃+* A) : MaximalSpectrum A ≃ MaximalSpectrum A where
  toFun m := ⟨m.asIdeal.comap σ, Ideal.comap_isMaximal_of_surjective σ σ.surjective⟩
  invFun m := ⟨m.asIdeal.comap σ.symm, Ideal.comap_isMaximal_of_surjective σ.symm σ.symm.surjective⟩
  left_inv m := MaximalSpectrum.ext (Ideal.ext fun x => by
    change σ (σ.symm x) ∈ m.asIdeal ↔ x ∈ m.asIdeal
    rw [RingEquiv.apply_symm_apply])
  right_inv m := MaximalSpectrum.ext (Ideal.ext fun x => by
    change σ.symm (σ x) ∈ m.asIdeal ↔ x ∈ m.asIdeal
    rw [RingEquiv.symm_apply_apply])

/-- The permutation of residue fields induced by a ring automorphism. -/
def factorIndex (σ : A ≃+* A) : Fin (ofArtinian A).count ≃ Fin (ofArtinian A).count :=
  ((maximalEnum A).trans (maximalComap σ)).trans (maximalEnum A).symm

theorem maximalEnum_factorIndex (σ : A ≃+* A) (i : Fin (ofArtinian A).count) :
    (maximalEnum A (factorIndex σ i)).asIdeal = (maximalEnum A i).asIdeal.comap σ := by
  change (maximalEnum A ((maximalEnum A).symm (maximalComap σ (maximalEnum A i)))).asIdeal = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem maximalEnum_map_factorIndex (σ : A ≃+* A) (i : Fin (ofArtinian A).count) :
    (maximalEnum A i).asIdeal =
      Ideal.map (σ : A →+* A) (maximalEnum A (factorIndex σ i)).asIdeal := by
  rw [maximalEnum_factorIndex]
  exact (Ideal.map_comap_of_surjective _ σ.surjective _).symm

/-- The action on residue fields induced by a ring automorphism. -/
def factorAction (σ : A ≃+* A) : RegularFactorAction (ofArtinian A) where
  index := factorIndex σ
  transport i := Ideal.quotientEquiv _ _ σ (maximalEnum_map_factorIndex σ i)

theorem factorAction_transport_mk (σ : A ≃+* A) (i : Fin (ofArtinian A).count) (a : A) :
    (factorAction σ).transport i
        (Ideal.Quotient.mk (maximalEnum A ((factorAction σ).index i)).asIdeal a) =
      Ideal.Quotient.mk (maximalEnum A i).asIdeal (σ a) :=
  rfl

theorem factorAction_apply_coordinates (σ : A ≃+* A) (x : A) :
    (factorAction σ).apply ((ofArtinian A).coordinates x) = (ofArtinian A).coordinates (σ x) :=
  rfl

theorem factorAction_iterate_coordinates (σ : A ≃+* A) (x : A) (k : ℕ) :
    (factorAction σ).apply^[k] ((ofArtinian A).coordinates x) =
      (ofArtinian A).coordinates ((σ : A → A)^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      factorAction_apply_coordinates, ih]

theorem factorAction_symm_apply (σ : A ≃+* A) (x : A) :
    (ofArtinian A).coordinates.symm ((factorAction σ).apply ((ofArtinian A).coordinates x)) =
      σ x := by
  rw [factorAction_apply_coordinates, RingEquiv.symm_apply_apply]

/-- The automorphism of a residue field fixed by the permutation. -/
abbrev fixedFactorAut (σ : A ≃+* A) (i : Fin (ofArtinian A).count)
    (h : (factorAction σ).index i = i) :
    (ofArtinian A).fieldAt i ≃+* (ofArtinian A).fieldAt i :=
  (RingEquiv.cast (R := (ofArtinian A).fieldAt) h.symm).trans ((factorAction σ).transport i)

theorem fixedFactorAut_mk (σ : A ≃+* A) (i : Fin (ofArtinian A).count)
    (h : (factorAction σ).index i = i) (a : A) :
    fixedFactorAut σ i h (Ideal.Quotient.mk (maximalEnum A i).asIdeal a) =
      Ideal.Quotient.mk (maximalEnum A i).asIdeal (σ a) := by
  change (factorAction σ).transport i (RingEquiv.cast (R := (ofArtinian A).fieldAt) h.symm
    (Ideal.Quotient.mk (maximalEnum A i).asIdeal a)) = _
  rw [ofArtinian_cast_mk]
  rfl

theorem factorIndex_involutive (σ : A ≃+* A) (hσ : ∀ x, σ (σ x) = x) :
    Function.Involutive (factorAction σ).index := by
  intro i
  apply (maximalEnum A).injective
  apply MaximalSpectrum.ext
  change (maximalEnum A (factorIndex σ (factorIndex σ i))).asIdeal = _
  rw [maximalEnum_factorIndex, maximalEnum_factorIndex]
  ext x
  simp only [Ideal.mem_comap, hσ]

/-- At a factor fixed by the permutation, an involution that moves some element modulo the
maximal ideal induces a quadratic field automorphism with norm `x ↦ τ x * x`. -/
theorem fixedFactor_quadratic (σ : A ≃+* A) (hσ : ∀ x, σ (σ x) = x)
    (i : Fin (ofArtinian A).count) (h : (factorAction σ).index i = i)
    (hmove : ∃ a : A, σ a - a ∉ (maximalEnum A i).asIdeal)
    [CharZero ((ofArtinian A).fieldAt i)] :
    let τ := fixedFactorAut σ i h
    Module.finrank (fixedField τ) ((ofArtinian A).fieldAt i) = 2 ∧
      ∀ x : (ofArtinian A).fieldAt i,
        ((Algebra.norm (fixedField τ) x : fixedField τ) : (ofArtinian A).fieldAt i) = τ x * x := by
  refine involution_fixedField_quadratic (K := (ofArtinian A).fieldAt i)
    (fixedFactorAut σ i h) ?_ ?_
  · intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [fixedFactorAut_mk, fixedFactorAut_mk, hσ]
  · obtain ⟨a, ha⟩ := hmove
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [fixedFactorAut_mk]
    intro heq
    apply ha
    rw [← Ideal.Quotient.eq]
    exact heq

theorem factorIndex_index (σ : A ≃+* A) (hσ : ∀ x, σ (σ x) = x)
    (i : Fin (ofArtinian A).count) :
    (factorAction σ).index ((factorAction σ).index i) = i :=
  factorIndex_involutive σ hσ i

/-- At a factor exchanged by an involution, the product `σ(x) x` of a unit with value one at
the factor can be prescribed there, and is then the transported value at the partner. -/
theorem exchangedFactor_norm (σ : A ≃+* A) (hσ : ∀ x, σ (σ x) = x)
    (i : Fin (ofArtinian A).count) (hne : (factorAction σ).index i ≠ i)
    (y : ((ofArtinian A).fieldAt i)ˣ) :
    ∃ x : (∀ j, (ofArtinian A).fieldAt j)ˣ,
      x.val i = 1 ∧ (factorAction σ).apply x.val i * x.val i = y ∧
      (factorAction σ).apply x.val ((factorAction σ).index i) *
          x.val ((factorAction σ).index i) =
        (factorAction σ).transport ((factorAction σ).index i)
          (RingEquiv.cast (R := (ofArtinian A).fieldAt)
            (factorIndex_index σ hσ i).symm (y : (ofArtinian A).fieldAt i)) := by
  classical
  have hji := factorIndex_index σ hσ i
  have hne' : (factorAction σ).index ((factorAction σ).index i) ≠ (factorAction σ).index i := by
    rw [hji]
    exact Ne.symm hne
  let u : ((ofArtinian A).fieldAt ((factorAction σ).index i))ˣ :=
    Units.map (((factorAction σ).transport i).symm : _ →* _) y
  refine ⟨MulEquiv.piUnits.symm (Function.update 1 ((factorAction σ).index i) u), ?_, ?_, ?_⟩
  · change (Function.update (1 : ∀ k, ((ofArtinian A).fieldAt k)ˣ)
      ((factorAction σ).index i) u i).val = 1
    rw [Function.update_of_ne (Ne.symm hne)]
    rfl
  · change (factorAction σ).transport i
        (Function.update (1 : ∀ k, ((ofArtinian A).fieldAt k)ˣ) ((factorAction σ).index i) u
          ((factorAction σ).index i)).val *
      (Function.update (1 : ∀ k, ((ofArtinian A).fieldAt k)ˣ)
        ((factorAction σ).index i) u i).val = y
    rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
    change (factorAction σ).transport i (((factorAction σ).transport i).symm y.val) * 1 = y.val
    rw [RingEquiv.apply_symm_apply, mul_one]
  · change (factorAction σ).transport ((factorAction σ).index i)
        (Function.update (1 : ∀ k, ((ofArtinian A).fieldAt k)ˣ) ((factorAction σ).index i) u
          ((factorAction σ).index ((factorAction σ).index i))).val *
      (Function.update (1 : ∀ k, ((ofArtinian A).fieldAt k)ˣ) ((factorAction σ).index i) u
          ((factorAction σ).index i)).val = _
    rw [Function.update_of_ne hne', Function.update_self]
    change (factorAction σ).transport ((factorAction σ).index i) 1 *
      ((factorAction σ).transport i).symm y.val = _
    rw [map_one, one_mul, RingEquiv.symm_apply_eq]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y : (ofArtinian A).fieldAt i)
    rw [← ha, ofArtinian_cast_mk, factorAction_transport_mk, factorAction_transport_mk, hσ]

end RegularFieldFactors

end SimilitudeModel

end Langlands.BaseChange.Unitary
