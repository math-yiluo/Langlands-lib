import Langlands.Representation.Unitary.IsotypicPolynomialIdentityPrimaryOccurrenceProof
import Langlands.Representation.Archimedean.UnitaryCommutant

/-! # Finite isotypic dimensions from polynomial identities -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Matrix
open Langlands.Algebra Langlands.OperatorAlgebra

set_option autoImplicit false

namespace Langlands.IsotypicOccurrence

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An irreducibly acting star algebra with a standard identity on its norm closure
acts on a finite-dimensional Hilbert space. -/
private theorem finiteDimensional_of_standardPolynomial [Nontrivial H]
    (B : StarSubalgebra ℂ (H →L[ℂ] H))
    (hirr : ∀ Q : Submodule ℂ H, IsClosed (Q : Set H) →
      (∀ b ∈ B, ∀ x ∈ Q, b x ∈ Q) → Q = ⊥ ∨ Q = ⊤)
    (k : ℕ)
    (hPI : ∀ x : Fin (2 * k + 1) → H →L[ℂ] H, (∀ i, x i ∈ B.topologicalClosure) →
      standardPolynomial x = 0) : FiniteDimensional ℂ H := by
  let A := B.topologicalClosure
  have : IsClosed (A : Set (H →L[ℂ] H)) := B.isClosed_topologicalClosure
  have hprime := closure_prime B ∅ (by simp) (fun Q hQ hQB _ => hirr Q hQ hQB)
  obtain ⟨p, hpA, hp, hpp, hp0, hmin⟩ := exists_minimal_projection A hprime k hPI
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀, p ξ₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hp0 (ContinuousLinearMap.ext h)
  let ξ := p ξ₀
  have hpξ : p ξ = ξ := by
    change (p * p) ξ₀ = p ξ₀
    rw [hpp]
  let ev : B →ₗ[ℂ] H :=
    { toFun := fun b => (b : H →L[ℂ] H) ξ
      map_add' := fun b c => by simp
      map_smul' := fun c b => by simp }
  have hev (b : B) : ev b = (b : H →L[ℂ] H) ξ := rfl
  have hξ : ξ ∈ ev.range := ⟨1, by simp [hev]⟩
  have hrank : Module.rank ℂ ev.range ≤ (k : ℕ) := by
    apply rank_le
    intro s hs
    by_contra hcard
    push Not at hcard
    let v : s → H := fun i => ((i : ev.range) : H)
    have hv : LinearIndependent ℂ v := hs.map' ev.range.subtype (Submodule.ker_subtype _)
    let W := Submodule.span ℂ (Set.range v)
    have hWdim : Module.finrank ℂ W = s.card := by
      rw [finrank_span_eq_card hv, Fintype.card_coe]
    have hWle : W ≤ ev.range :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (i : ev.range).2)
    have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
    let basis := stdOrthonormalBasis ℂ W
    have hb (i : Fin (Module.finrank ℂ W)) :
        ∃ b : B, (b : H →L[ℂ] H) ξ = ((basis i : W) : H) := hWle (basis i).2
    choose b hb using hb
    let x (i : Fin (Module.finrank ℂ W)) := (b i : H →L[ℂ] H) * p
    have hxξ (i : Fin (Module.finrank ℂ W)) : x i ξ = ((basis i : W) : H) := by
      simp only [x, mul_apply_eq_comp, hpξ, hb]
    have hxA (i : Fin (Module.finrank ℂ W)) : x i ∈ A :=
      A.mul_mem (B.le_topologicalClosure (b i).2) hpA
    have hxne (i : Fin (Module.finrank ℂ W)) : x i ≠ 0 := by
      intro hi
      have h := hxξ i
      rw [hi, zero_apply] at h
      have hn : ‖((basis i : W) : H)‖ = 1 := basis.orthonormal.1 i
      rw [← h, norm_zero] at hn
      exact zero_ne_one hn
    have hxx (i j : Fin (Module.finrank ℂ W)) (hij : i ≠ j) : star (x i) * x j = 0 := by
      obtain ⟨c, hc⟩ := corner_eq_smul A hpA hp hpp hmin
        (mul_mem (star_mem (B.le_topologicalClosure (b i).2)) (B.le_topologicalClosure (b j).2))
      have heq : star (x i) * x j = c • p := by
        rw [← hc]
        simp only [x, star_mul, hp.star_eq, mul_assoc]
      have horth : ⟪x i ξ, x j ξ⟫_ℂ = 0 := by
        rw [hxξ, hxξ, ← Submodule.coe_inner, (orthonormal_iff_ite.mp basis.orthonormal),
          ite_eq_right_iff.mpr (fun h => absurd h hij)]
      have hinner : ⟪ξ, (star (x i) * x j) ξ⟫_ℂ = 0 := by
        rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, horth]
      rw [heq, smul_apply, hpξ, inner_smul_right] at hinner
      have hc0 := (mul_eq_zero.mp hinner).resolve_right (inner_self_ne_zero.mpr hξ₀)
      simp [heq, hc0]
    let F (i : ℕ) : H →L[ℂ] H :=
      if hi : i < Module.finrank ℂ W then x ⟨i, hi⟩ * star (x ⟨i, hi⟩) else 0
    have hdim (i : ℕ) (hi : i ≤ k) : i < Module.finrank ℂ W := by omega
    apply false_of_orthogonal A hprime k hPI F
    · intro i hi
      simp only [F, hdim i hi, ↓reduceDIte]
      exact mul_mem (hxA _) (star_mem (hxA _))
    · intro i hi
      simp only [F, hdim i hi, ↓reduceDIte, Ne, mul_star_self_eq_zero]
      exact hxne _
    · intro i hi j hj hij
      simp only [F, hdim i hi, hdim j hj, ↓reduceDIte]
      rw [mul_assoc, ← mul_assoc (star (x _)),
        hxx _ _ (fun h => hij (congrArg Fin.val h)), zero_mul, mul_zero]
    · intro i hi
      simp only [F, hdim i hi, ↓reduceDIte]
      exact IsSelfAdjoint.mul_star_self _
  let : FiniteDimensional ℂ ev.range :=
    Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hrank Cardinal.natCast_lt_aleph0)
  have hinv : ∀ b ∈ B, ∀ x ∈ ev.range, b x ∈ ev.range := by
    rintro b hb _ ⟨c, rfl⟩
    exact ⟨⟨b, hb⟩ * c, rfl⟩
  have htop : ev.range = ⊤ := (hirr ev.range ev.range.closed_of_finiteDimensional hinv).resolve_left
    (fun h => hξ₀ ((Submodule.mem_bot ℂ).mp (h ▸ hξ)))
  exact Module.Finite.equiv (LinearEquiv.ofEq _ _ htop ≪≫ₗ Submodule.topEquiv)

end Operators

universe uG uE

open Langlands.Analysis

/-- A subgroup with isotypic polynomial identities has finite-dimensional
isotypic subspaces for strongly continuous irreducible unitary representations. -/
def IsotypicPolynomialIdentityAdmissibilityStatement : Prop :=
  ∀ {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (K : Subgroup G),
    HasIsotypicPolynomialIdentities.{uE, uG} μ K →
    ∀ {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (π : G →* (E →L[ℂ] E)),
      (∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y) →
      (∀ x, Continuous fun g => π g x) →
      Archimedean.IsTopologicallyIrreducible π →
      ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
        (∀ k, τ k ∈ Matrix.unitaryGroup (Fin d) ℂ) →
        (∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ x ∈ W, τ k *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤) →
        FiniteDimensional ℂ (isotypicSubspace π K d τ)

/-- Compress the integrated operators, transport the identity to the norm-closed
star algebra and apply irreducibility of the compressed action. -/
theorem isotypicPolynomialIdentityAdmissibility :
    IsotypicPolynomialIdentityAdmissibilityStatement.{uG, uE} := by
  intro G _ _ _ _ _ _ _ μ _ K hPI E _ _ _ π hinner hcont hirr d τ hτc hτu hτirr
  obtain ⟨r, hr⟩ := hPI d τ hτc hτu hτirr
  set M := isotypicSubspace π K d τ with hMdef
  have hclosed : IsClosed (M : Set E) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hclosed.completeSpace_coe
  by_cases hM : M = ⊥
  · rw [hM]
    infer_instance
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hM
  have : IsScalarTower ℂ (M →L[ℂ] M) (M →L[ℂ] M) :=
    IsScalarTower.right (R := ℂ) (A := M →L[ℂ] M)
  have : SMulCommClass ℂ (M →L[ℂ] M) (M →L[ℂ] M) :=
    Algebra.to_smulCommClass (R := ℂ) (A := M →L[ℂ] M)
  let S : Set (M →L[ℂ] M) := compressions μ hinner hcont M
  let N := NonUnitalStarAlgebra.adjoin ℂ (isotypicCompressions μ π K d τ)
  let D : (M →L[ℂ] M) →⋆ₙₐ[ℂ] (E →L[ℂ] E) := dilateHom M
  have hdilate : NonUnitalStarAlgebra.adjoin ℂ S ≤ N.comap D :=
    NonUnitalStarAlgebra.adjoin_le (by
      rintro _ ⟨f, hf, rfl⟩
      exact NonUnitalStarAlgebra.subset_adjoin ℂ _
        ⟨f, hf, intOp μ hinner hcont f hf, fun x => rfl, rfl⟩)
  have hPI' (y : Fin (r + 1) → M →L[ℂ] M)
      (hy : ∀ i, y i ∈ NonUnitalStarAlgebra.adjoin ℂ S) : standardPolynomial y = 0 := by
    apply dilate_injective M
    change D (standardPolynomial y) = D 0
    rw [map_standardPolynomial_succ, map_zero]
    exact standardPolynomial_eq_zero_of_le (Nat.le_succ r) (hr E π hinner hcont) _
      (fun i => hdilate (hy i))
  have hMc : ∀ c ∈ commutant π, ∀ x ∈ M, c x ∈ M :=
    fun _ hc _ hx => map_mem_isotypicSubspace hc K d τ hx
  apply finiteDimensional_of_standardPolynomial (StarAlgebra.adjoin ℂ S) ?_ (r + 1)
    (standardPolynomial_adjoin_closure_eq_zero S hPI')
  intro Q hQ hQS
  apply eq_bot_or_eq_top_compression μ hinner hcont hMc
    (fun W hW hWπ _ => hirr.2 W hW hWπ) Q hQ hQS
  rintro _ ⟨c, hc, rfl⟩ x hx
  obtain ⟨z, rfl⟩ := Archimedean.exists_eq_scalar_of_unitary_commute π hinner hirr c hc
  have heq : corner M (z • ContinuousLinearMap.id ℂ E) x = z • x := by
    apply Subtype.ext
    rw [coe_corner_apply]
    change M.starProjection (z • (x : E)) = z • (x : E)
    exact Submodule.starProjection_eq_self_iff.mpr (M.smul_mem z x.2)
  rw [heq]
  exact Q.smul_mem z hx

end Langlands.IsotypicOccurrence
