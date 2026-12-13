import Langlands.LinearAlgebra.FiniteMatrixGroupFixedSpace
import Langlands.Shimura.Unitary.HarrisCMTypePrimes
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Specializing CM characteristic polynomials -/

noncomputable section
open NumberField Module IsLocalRing Polynomial
namespace Langlands.AbelianScheme.CM

/-- The rank of a projector can be read without dividing integers in the field. -/
theorem rank_idempotent {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (f : Module.End k V) (hf : IsIdempotentElem f) :
    finrank k (LinearMap.range f) = rootMultiplicity 1 f.charpoly := by
  have h := FiniteMatrixGroup.charpoly_eq_of_mul_self_eq_smul f (one_ne_zero : (1 : k) ≠ 0)
    (by rw [one_smul]; exact hf)
  have hn := f.charpoly_monic.ne_zero
  rw [h] at hn ⊢
  rw [rootMultiplicity_mul hn, rootMultiplicity_X_sub_C_pow,
    rootMultiplicity_eq_zero (by simp [IsRoot.def]), add_zero]

private theorem multiplicity_product {k ι : Type*} [Field k] [Fintype ι] (f : ι → k) :
    rootMultiplicity 1 (∏ i, (X - C (f i))) = Nat.card {i // 1 = f i} := by
  classical
  rw [← count_roots, roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _)]
  simp_rw [roots_X_sub_C]
  rw [Multiset.bind_singleton, Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    {p : ℕ} [Fact p.Prime]

private theorem residue_map {K : Type*} [Field K] (f : R →+* K) (hp : f p = 0) :
    ∃ g : ResidueField R →+* K, g.comp (residue R) = f := by
  have hn : RingHom.ker f ≠ ⊥ := by
    intro h
    have h' : (p : R) ∈ RingHom.ker f := hp
    rw [h, Ideal.mem_bot] at h'
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h')
  have he := eq_maximalIdeal ((RingHom.ker_isPrime f).isMaximal hn)
  exact ⟨Ideal.Quotient.lift (maximalIdeal R) f (fun a ha => (he.symm.le ha : a ∈ RingHom.ker f)), rfl⟩

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

/-- The selected character takes integral values in the valuation ring. -/
def integralCharacter (θ : ℂ →+* PadicAlgCl p) (σ : L →+* ℂ) :
    𝓞 L →+* (PadicAlgCl.valued p).v.integer :=
  ((θ.comp σ).comp (algebraMap (𝓞 L) L)).codRestrict _
    (Shimura.valuation_embedding_le_one (Shimura.harrisValuation p θ) σ)

omit [IsCMField L] in
theorem residue_integralCharacter_eq_one (θ : ℂ →+* PadicAlgCl p) (σ : L →+* ℂ) (x : 𝓞 L) :
    residue _ (integralCharacter θ σ x) = 1 ↔ x - 1 ∈ (Shimura.harrisPrime p θ σ).asIdeal := by
  rw [← sub_eq_zero, ← map_one (residue _), ← map_sub, ← map_one (integralCharacter θ σ),
    ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, Shimura.harrisPrime_asIdeal,
    Shimura.mem_embeddingIdeal]
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one

/-- Read the multiplicity of one on a closed fibre from a factorization over
an algebraic closure of the p-adic field. -/
theorem residue_multiplicity (θ : ℂ →+* PadicAlgCl p) (Φ : Global.CMType L)
    (x : 𝓞 L) (ρ : R →+* PadicAlgCl p) (hρ : ∀ a, (PadicAlgCl.valued p).v (ρ a) ≤ 1)
    (P : R[X]) (hP : P.map ρ = ∏ σ : {σ : L →+* ℂ // σ ∈ Φ}, (X - C (θ (σ.val x)))) :
    rootMultiplicity 1 (P.map (residue R)) = Nat.card {σ : L →+* ℂ // σ ∈ Φ ∧
      x - 1 ∈ (Shimura.harrisPrime p θ σ).asIdeal} := by
  let v := (PadicAlgCl.valued p).v
  let ρ' := ρ.codRestrict v.integer hρ
  let t (σ : {σ : L →+* ℂ // σ ∈ Φ}) : v.integer :=
    integralCharacter θ σ.val x
  have hP' : P.map ρ' = ∏ σ, (X - C (t σ)) := by
    apply Polynomial.map_injective v.integer.subtype Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    exact hP
  let r := residue v.integer
  have hr (a : v.integer) : r a = 0 ↔ v a < 1 := by
    rw [residue_eq_zero_iff, mem_maximalIdeal]
    exact Valuation.Integer.not_isUnit_iff_valuation_lt_one
  have hp : (r.comp ρ') p = 0 := by
    rw [RingHom.comp_apply, hr]
    change v (ρ p) < 1
    have h := Shimura.harrisValuation_natCast_lt_one p θ
    rw [Shimura.harrisValuation_apply, map_natCast] at h
    rw [map_natCast]; exact h
  obtain ⟨g, hg⟩ := residue_map (p := p) (r.comp ρ') hp
  rw [eq_rootMultiplicity_map g.injective, map_one, Polynomial.map_map, hg,
    ← Polynomial.map_map, hP', Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  rw [multiplicity_product]
  refine Nat.card_congr ((Equiv.subtypeEquivRight ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun σ => σ ∈ Φ)
      (fun σ => x - 1 ∈ (Shimura.harrisPrime p θ σ).asIdeal)))
  intro σ
  exact eq_comm.trans (residue_integralCharacter_eq_one θ σ.val x)

end Langlands.AbelianScheme.CM
