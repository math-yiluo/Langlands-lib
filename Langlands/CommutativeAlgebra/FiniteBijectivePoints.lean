import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.GoingUp
import Langlands.GroupScheme.KostantRosenlicht.Points

/-! # Finite maps that are bijective on rational points of a normal domain -/

noncomputable section

open Polynomial

namespace Langlands.CommutativeAlgebra.FiniteBijectivePoints

open Langlands.GroupScheme.KostantRosenlicht

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- Points extend along injective integral maps: if `f : R → S` is an injective integral map of
`k`-algebras and `S` is of finite type, every `k`-point of `R` is the restriction of a
`k`-point of `S` (lying over). -/
theorem exists_algHom_comp_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra k R]
    [Algebra k S] [Algebra.FiniteType k S] (f : R →ₐ[k] S) (hf : Function.Injective f)
    (hint : (f : R →+* S).IsIntegral) (χ : R →ₐ[k] k) :
    ∃ ψ : S →ₐ[k] k, ψ.comp f = χ := by
  let _ : Algebra R S := (f : R →+* S).toAlgebra
  have : Algebra.IsIntegral R S := ⟨hint⟩
  have hmax : (RingHom.ker χ).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective χ fun c => ⟨algebraMap k R c, by simp⟩
  have hker : RingHom.ker (algebraMap R S) ≤ RingHom.ker χ := by
    intro x hx
    have hx0 : f x = 0 := hx
    have : x = 0 := hf (by rw [hx0, map_zero])
    simp [this]
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := S)
    (RingHom.ker χ) hker
  obtain ⟨ψ, hψ⟩ := exists_algHom_ker_eq (k := k) Q
  refine ⟨ψ, AlgHom.ext fun r => ?_⟩
  have hr : r - algebraMap k R (χ r) ∈ RingHom.ker χ := by simp [RingHom.mem_ker]
  rw [← hQP, Ideal.under, Ideal.mem_comap, ← hψ, RingHom.mem_ker] at hr
  have hr' : ψ (f (r - algebraMap k R (χ r))) = 0 := hr
  rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, sub_eq_zero] at hr'
  simpa using hr'

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B]
  [IsScalarTower k A B]

/-- A finite map from a finite-type normal domain to a reduced ring is bijective as soon as it
is bijective on `k`-points, over an algebraically closed field `k` of characteristic zero. -/
theorem bijective_algebraMap_of_bijective_points [CharZero k] [IsDomain A]
    [IsIntegrallyClosed A] [IsReduced B] [Algebra.FiniteType k A] [Module.Finite A B]
    (h : Function.Bijective fun χ : B →ₐ[k] k => χ.comp (IsScalarTower.toAlgHom k A B)) :
    Function.Bijective (algebraMap A B) := by
  classical
  set φ : A →ₐ[k] B := IsScalarTower.toAlgHom k A B with hφ
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have hint : (algebraMap A B).IsIntegral := fun x => Algebra.IsIntegral.isIntegral x
  -- Points of `B` are determined by their restrictions to `A`.
  have hres : ∀ χ₁ χ₂ : B →ₐ[k] k, χ₁.comp φ = χ₂.comp φ → χ₁ = χ₂ := fun _ _ e => h.1 e
  -- (i) injectivity
  have hinj : Function.Injective (algebraMap A B) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    refine eq_zero_of_forall_algHom (k := k) fun χ => ?_
    obtain ⟨ψ, hψ⟩ := h.2 χ
    rw [← hψ]
    change ψ (algebraMap A B a) = 0
    rw [ha, map_zero]
  have hzero : ∀ b : B, (∀ χ : B →ₐ[k] k, χ b = 0) → b = 0 := fun _ hb =>
    eq_zero_of_forall_algHom (k := k) hb
  -- (ii) `B` is a domain
  have : Nontrivial B := nontrivial_of_ne (algebraMap A B 0) (algebraMap A B 1)
    (hinj.ne zero_ne_one)
  have key : ∀ c : B, Ideal.comap (algebraMap A B) (Ideal.span {c}) = ⊥ → c = 0 := by
    intro c hc
    apply hzero
    intro χ
    let f : A →ₐ[k] B ⧸ Ideal.span {c} := (Ideal.Quotient.mkₐ k _).comp φ
    have hf : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have : a ∈ Ideal.comap (algebraMap A B) (Ideal.span {c}) := by
        rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
        exact ha
      rw [hc] at this
      exact this
    have hfi : (f : A →+* B ⧸ Ideal.span {c}).IsIntegral := by
      have : (f : A →+* B ⧸ Ideal.span {c}) =
          (Ideal.Quotient.mk (Ideal.span {c})).comp (algebraMap A B) := rfl
      rw [this]
      exact RingHom.IsIntegral.trans _ _ hint
        (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
    have : Algebra.FiniteType k (B ⧸ Ideal.span {c}) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _)
        Ideal.Quotient.mk_surjective
    obtain ⟨ψ, hψ⟩ := exists_algHom_comp_eq f hf hfi (χ.comp φ)
    have hχ : ψ.comp (Ideal.Quotient.mkₐ k (Ideal.span {c})) = χ := hres _ _ hψ
    rw [← hχ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self c), map_zero]
  have : IsDomain B := by
    refine @NoZeroDivisors.to_isDomain B _ _ ⟨fun {b₁ b₂} h₁₂ => ?_⟩
    have hJ : Ideal.comap (algebraMap A B) (Ideal.span {b₁}) = ⊥ ∨
        Ideal.comap (algebraMap A B) (Ideal.span {b₂}) = ⊥ := by
      by_contra hcon
      push Not at hcon
      obtain ⟨a₁, ha₁, ha₁'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcon.1
      obtain ⟨a₂, ha₂, ha₂'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcon.2
      rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at ha₁ ha₂
      obtain ⟨c₁, hc₁⟩ := ha₁
      obtain ⟨c₂, hc₂⟩ := ha₂
      have : algebraMap A B (a₁ * a₂) = algebraMap A B 0 := by
        rw [map_mul, ← hc₁, ← hc₂, map_zero,
          show c₁ * b₁ * (c₂ * b₂) = c₁ * c₂ * (b₁ * b₂) by ring, h₁₂, mul_zero]
      exact mul_ne_zero ha₁' ha₂' (hinj this)
    rcases hJ with hJ | hJ
    · exact Or.inl (key _ hJ)
    · exact Or.inr (key _ hJ)
  -- (iii) surjectivity
  refine ⟨hinj, fun b => ?_⟩
  have hb : IsIntegral A b := Algebra.IsIntegral.isIntegral b
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have hμm : (minpoly A b).Monic := minpoly.monic hb
  have hdeg : (minpoly A b).natDegree = 1 := by
    by_contra hd
    have hd2 : 2 ≤ (minpoly A b).natDegree := by
      have := minpoly.natDegree_pos hb
      omega
    set μ := minpoly A b with hμ
    obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant μ (derivative μ) le_rfl le_rfl
      (Or.inl (by omega))
    set δ := resultant μ (derivative μ) with hδdef
    -- The resultant is nonzero, by separability over the fraction field.
    have hδ : δ ≠ 0 := by
      let K := FractionRing A
      have hK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
      have : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
      have : CharZero K := charZero_of_injective_algebraMap hK
      have hirr : Irreducible (μ.map (algebraMap A K)) :=
        (hμm.irreducible_iff_irreducible_map_fraction_map).1 (minpoly.irreducible hb)
      have hsep : (μ.map (algebraMap A K)).Separable := hirr.separable
      have hne := resultant_ne_zero _ _ hsep
      rw [derivative_map, hμm.natDegree_map, natDegree_map_eq_of_injective hK,
        resultant_map_map] at hne
      intro h0
      exact hne (by rw [← hδdef, h0, map_zero])
    obtain ⟨χ, hχ⟩ : ∃ χ : A →ₐ[k] k, χ δ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hδ (eq_zero_of_forall_algHom (k := k) hall)
    -- The reduction of `μ` at `χ` is separable of degree at least two.
    have hsep : (μ.map (χ : A →+* k)).Separable := by
      have e := congrArg (Polynomial.map (χ : A →+* k)) hpq
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at e
      rw [← derivative_map] at e
      refine ⟨C (χ δ)⁻¹ * p.map (χ : A →+* k), C (χ δ)⁻¹ * q.map (χ : A →+* k), ?_⟩
      have : C (χ δ)⁻¹ * (μ.map (χ : A →+* k) * p.map (χ : A →+* k) +
          derivative (μ.map (χ : A →+* k)) * q.map (χ : A →+* k)) = 1 := by
        rw [e, ← C_mul]
        simp [hχ]
      rw [← this]
      ring
    have hdegχ : (μ.map (χ : A →+* k)).natDegree = μ.natDegree := hμm.natDegree_map _
    have hroots : 1 < (μ.map (χ : A →+* k)).roots.toFinset.card := by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
        IsAlgClosed.card_roots_eq_natDegree, hdegχ]
      omega
    obtain ⟨r₁, r₂, hr₁, hr₂, hne⟩ := Finset.one_lt_card_iff.mp hroots
    rw [Multiset.mem_toFinset, mem_roots (hμm.map _).ne_zero, IsRoot, eval_map] at hr₁ hr₂
    -- The comparison map `k`-algebra map from `A[X]/(μ)` to `B`.
    have hμb : μ.eval₂ (φ : A →+* B) b = 0 := minpoly.aeval A b
    let f : AdjoinRoot μ →ₐ[k] B := AdjoinRoot.liftAlgHom μ φ b hμb
    have hfinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [AdjoinRoot.liftAlgHom_mk] at hx
      exact AdjoinRoot.mk_eq_zero.mpr (minpoly.isIntegrallyClosed_dvd hb hx)
    have hfφ : f.comp (IsScalarTower.toAlgHom k A (AdjoinRoot μ)) = φ := by
      ext a
      simp [f, AdjoinRoot.algebraMap_eq]
    have hfint : (f : AdjoinRoot μ →+* B).IsIntegral := by
      refine RingHom.IsIntegral.tower_top (f := (AdjoinRoot.of μ : A →+* AdjoinRoot μ))
        (g := (f : AdjoinRoot μ →+* B)) ?_
      have : (f : AdjoinRoot μ →+* B).comp (AdjoinRoot.of μ) = algebraMap A B := by
        ext a
        simp [f, φ]
      rw [this]
      exact hint
    have : Algebra.FiniteType k (AdjoinRoot μ) :=
      Algebra.FiniteType.trans (S := A) inferInstance inferInstance
    have point : ∀ r : k, eval₂ (χ : A →+* k) r μ = 0 →
        ∃ ψ : B →ₐ[k] k, ψ.comp φ = χ ∧ ψ b = r := by
      intro r hr
      obtain ⟨ψ, hψ⟩ := exists_algHom_comp_eq f hfinj hfint (AdjoinRoot.liftAlgHom μ χ r hr)
      refine ⟨ψ, ?_, ?_⟩
      · rw [← hfφ, ← AlgHom.comp_assoc, hψ]
        ext a
        simp [AdjoinRoot.algebraMap_eq]
      · have := congrArg (fun g : AdjoinRoot μ →ₐ[k] k => g (AdjoinRoot.root μ)) hψ
        simpa [f] using this
    obtain ⟨ψ₁, hψ₁, hb₁⟩ := point r₁ hr₁
    obtain ⟨ψ₂, hψ₂, hb₂⟩ := point r₂ hr₂
    exact hne (by rw [← hb₁, ← hb₂, hres ψ₁ ψ₂ (hψ₁.trans hψ₂.symm)])
  have e := hμm.eq_X_add_C hdeg
  have hroot := minpoly.aeval A b
  rw [e, map_add, aeval_X, aeval_C] at hroot
  exact ⟨-(minpoly A b).coeff 0, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hroot).symm⟩

end Langlands.CommutativeAlgebra.FiniteBijectivePoints
