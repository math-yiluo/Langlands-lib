import Langlands.Cohomology.DivisibleSystem.EtaleAdicFiniteGenerationStatement
import Langlands.Cohomology.InverseLimit.MittagLefflerShortExactLimit

/-!
# Finite generation of adic étale cohomology

Milne, *Étale Cohomology* (1980), Chapter V, Lemma 1.11 and its proof, printed pp. 165–166:
for an `ℓ`-divisible system `T` of étale sheaves of `R`-modules whose torsion stages have finite
cohomology, over a coefficient ring `R` complete for the ideal `(ℓ)`, the limit cohomology
`lim_m H^q(X, T_m)` is `ℓ`-adically complete and finitely generated, and the reduction sequences
are short exact. This proves `EtaleAdicFiniteGenerationStatement`.

* `Langlands.Shimura.Coefficients.mem_principalPower_smul_top`, `isPrecomplete_pi`, `finite_of_finite_quotient`:
  module theory for a principal ideal `(a)`; a module that is `(a)`-adically separated, over an
  `(a)`-adically precomplete ring, with finite reduction modulo `a`, is finitely generated.
* `isAdicComplete_limit`, `finite_quotient_limit`: the limit of an inverse system of modules
  indexed by `ℕᵒᵖ` whose `r`-th projection has kernel `a ^ r` times the limit is
  `(a)`-adically complete, and its reduction modulo `a` embeds in the first stage.
* `adicCohomology_π_eq_zero_iff`: short exactness of the reduction sequence identifies the
  kernel of the projection `lim_m H^q(X, T_m) ⟶ H^q(X, T_r)` with `ℓ ^ r` times the limit.
* `etaleAdicFiniteGenerationStatement`: the statement itself.
-/

noncomputable section

namespace Langlands.Cohomology.DivisibleSystem

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w wS wR

section AdicAlgebra

variable {R : Type u} [CommRing R] (a : R)

/-- Congruence modulo `(a) ^ n • M` means that the difference is a multiple of `a ^ n`. -/
lemma smodEq_span_singleton_pow_iff {M : Type v} [AddCommGroup M] [Module R M] (n : ℕ)
    (x y : M) :
    x ≡ y [SMOD (Ideal.span {a} ^ n • ⊤ : Submodule R M)] ↔ ∃ z : M, a ^ n • z = x - y := by
  rw [SModEq.sub_mem, Langlands.Shimura.Coefficients.mem_principalPower_smul_top]

/-- A product of `(a)`-adically precomplete modules is `(a)`-adically precomplete: limits are
taken coordinatewise. -/
lemma isPrecomplete_pi {M : Type v} [AddCommGroup M] [Module R M]
    [IsPrecomplete (Ideal.span {a}) M] (ι : Type w) :
    IsPrecomplete (Ideal.span {a}) (ι → M) := by
  refine ⟨fun f hf => ?_⟩
  have hi : ∀ i, ∃ L : M, ∀ n,
      f n i ≡ L [SMOD (Ideal.span {a} ^ n • ⊤ : Submodule R M)] := by
    intro i
    refine IsPrecomplete.prec inferInstance fun {m n} hmn => ?_
    obtain ⟨z, hz⟩ := (smodEq_span_singleton_pow_iff a m _ _).1 (hf hmn)
    exact (smodEq_span_singleton_pow_iff a m _ _).2 ⟨z i, by simpa using congrFun hz i⟩
  choose L hL using hi
  refine ⟨L, fun n => (smodEq_span_singleton_pow_iff a n _ _).2 ?_⟩
  choose z hz using fun i => (smodEq_span_singleton_pow_iff a n _ _).1 (hL i n)
  exact ⟨z, funext fun i => by simpa using hz i⟩

/-- Over an `(a)`-adically precomplete ring, an `(a)`-adically separated module whose reduction
modulo `a` is finite is finitely generated: lifts of the elements of `M / a M` give a map from a
finite free module that is surjective modulo `a`, hence surjective (Mathlib's
`surjective_of_mkQ_comp_surjective`). -/
lemma finite_of_finite_quotient {M : Type v} [AddCommGroup M] [Module R M]
    [IsPrecomplete (Ideal.span {a}) R] [IsHausdorff (Ideal.span {a}) M]
    [Finite (M ⧸ (Ideal.span {a} • ⊤ : Submodule R M))] : Module.Finite R M := by
  classical
  let Q := M ⧸ (Ideal.span {a} • ⊤ : Submodule R M)
  have : Fintype Q := Fintype.ofFinite Q
  choose s hs using Submodule.Quotient.mk_surjective (Ideal.span {a} • ⊤ : Submodule R M)
  let f : (Q → R) →ₗ[R] M := Fintype.linearCombination R s
  have := isPrecomplete_pi a (M := R) Q
  have hf : Function.Surjective ((Ideal.span {a} • ⊤ : Submodule R M).mkQ ∘ₗ f) := by
    intro q
    refine ⟨Pi.single q 1, ?_⟩
    simp [f, hs]
  exact Module.Finite.of_surjective f (surjective_of_mkQ_comp_surjective hf)

end AdicAlgebra

section Limit

variable {R : Type u} [CommRing R] (a : R) (F : ℕᵒᵖ ⥤ ModuleCat.{v} R)
  (hF : ∀ (r : ℕ) (x : (limit F : ModuleCat.{v} R)),
    limit.π F (op r) x = 0 ↔ ∃ y, a ^ r • y = x)

include hF

/-- If the kernel of each projection `lim F ⟶ F r` is `a ^ r • lim F`, then two elements of the
limit are congruent modulo `(a) ^ r` exactly when their projections to `F r` agree. -/
lemma smodEq_limit_iff (r : ℕ) (x y : (limit F : ModuleCat.{v} R)) :
    x ≡ y [SMOD (Ideal.span {a} ^ r • ⊤ : Submodule R (limit F : ModuleCat.{v} R))] ↔
      limit.π F (op r) x = limit.π F (op r) y := by
  rw [smodEq_span_singleton_pow_iff, ← hF, map_sub, sub_eq_zero]

/-- If the kernel of each projection `lim F ⟶ F r` is `a ^ r • lim F`, then `lim F` is
`(a)`-adically complete: separatedness because an element with zero projections is zero, and
precompleteness because a Cauchy sequence `f` defines the compatible family
`r ↦ (projection of f r to F r)`, whose limit element is the limit of `f`. -/
lemma isAdicComplete_limit : IsAdicComplete (Ideal.span {a}) (limit F : ModuleCat.{v} R) := by
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · refine Concrete.limit_ext _ _ _ fun ⟨r⟩ => ?_
    exact (smodEq_limit_iff a F hF r x 0).1 (hx r)
  · let s : (F ⋙ CategoryTheory.forget (ModuleCat.{v} R)).sections :=
      ⟨fun j => limit.π F j (f j.unop), fun {i j} g => by
        change F.map g (limit.π F i (f i.unop)) = limit.π F j (f j.unop)
        rw [← CategoryTheory.comp_apply, limit.w]
        exact ((smodEq_limit_iff a F hF _ _ _).1 (hf (leOfHom g.unop))).symm⟩
    refine ⟨MittagLefflerLimit.limitMk F s, fun n => (smodEq_limit_iff a F hF n _ _).2 ?_⟩
    rw [MittagLefflerLimit.limit_π_limitMk]

/-- If the kernel of each projection `lim F ⟶ F r` is `a ^ r • lim F` and `F 1` is finite,
then the reduction of `lim F` modulo `a` is finite: the projection to `F 1` induces an injection
of `lim F / a lim F` into `F 1`. -/
lemma finite_quotient_limit [Finite (F.obj (op 1))] :
    Finite ((limit F : ModuleCat.{v} R) ⧸
      (Ideal.span {a} • ⊤ : Submodule R (limit F : ModuleCat.{v} R))) := by
  have hp : ∀ x : (limit F : ModuleCat.{v} R),
      x ∈ (Ideal.span {a} • ⊤ : Submodule R (limit F : ModuleCat.{v} R)) ↔
        (limit.π F (op 1)).hom x = 0 := by
    intro x
    have h₁ := Langlands.Shimura.Coefficients.mem_principalPower_smul_top a 1 x
    have h₂ := hF 1 x
    rw [pow_one, pow_one] at h₁
    rw [pow_one] at h₂
    exact h₁.trans h₂.symm
  let φ := (Ideal.span {a} • ⊤ : Submodule R (limit F : ModuleCat.{v} R)).liftQ
    (limit.π F (op 1)).hom (fun x hx => LinearMap.mem_ker.2 ((hp x).1 hx))
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ (fun x hx => (hp x).2 (LinearMap.mem_ker.1 hx))
  exact Finite.of_injective φ hφ

end Limit

/-- Multiplication by `ℓ ^ r` on an `R`-module, as the endomorphism `powSMul ℓ r M` of
`ModuleCat`, is scalar multiplication by `(ℓ : R) ^ r`. -/
lemma powSMul_apply_moduleCat {R : Type u} [Ring R] (M : ModuleCat.{v} R) (ℓ r : ℕ) (x : M) :
    powSMul ℓ r M x = ((ℓ : R) ^ r) • x := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  rfl

section Etale

open _root_.AlgebraicGeometry Langlands.Geometry

variable (X : Scheme.{u}) (R : Type u) [CommRing R]
  [HasDerivedCategory.{wS} (EtaleDerivedSections.ModuleSheaf X R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
variable {ℓ : ℕ} (T : DivisibleSystem (EtaleDerivedSections.ModuleSheaf X R) ℓ)

/-- If the reduction sequence `etaleReductionSequence X R T r q` is short exact, the kernel of
the projection `lim_m H^q(X, T m) ⟶ H^q(X, T r)` is `ℓ ^ r` times the limit: the projection
factors as the reduction modulo `ℓ ^ r` followed by the first map of the sequence, which is
injective. -/
lemma adicCohomology_π_eq_zero_iff {r q : ℕ}
    (hS : (etaleReductionSequence X R T r q).ShortExact)
    (x : (EtaleAdicCohomology.adicCohomology X R q).obj T.tower) :
    limit.π (T.tower ⋙ EtaleDerivedSections.cohomology X R q) (op r) x = 0 ↔
      ∃ y : (EtaleAdicCohomology.adicCohomology X R q).obj T.tower, ((ℓ : R) ^ r) • y = x := by
  have h₁ := ConcreteCategory.congr_hom (reductionπ_derivedAdicReductionSequence_f
    (EtaleDerivedSections.sections X R) T r q) x
  change (etaleReductionSequence X R T r q).f
      (reductionπ ℓ ((EtaleAdicCohomology.adicCohomology X R q).obj T.tower) r x) =
    limit.π (T.tower ⋙ EtaleDerivedSections.cohomology X R q) (op r) x at h₁
  rw [← h₁]
  have hexact : (ShortComplex.mk _ _ (powSMul_comp_reductionπ ℓ
      ((EtaleAdicCohomology.adicCohomology X R q).obj T.tower) r)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (reductionπIsCokernel ℓ _ r)
  constructor
  · intro h
    have h0 : reductionπ ℓ ((EtaleAdicCohomology.adicCohomology X R q).obj T.tower) r x = 0 :=
      hS.moduleCat_injective_f (h.trans (map_zero _).symm)
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hexact x h0
    exact ⟨y, (powSMul_apply_moduleCat _ ℓ r y).symm.trans hy⟩
  · rintro ⟨y, rfl⟩
    rw [← powSMul_apply_moduleCat, ← CategoryTheory.comp_apply, powSMul_comp_reductionπ]
    exact map_zero _

end Etale

/-- Milne, *Étale Cohomology*, Chapter V, Lemma 1.11: for every scheme `X`, every commutative
ring `R` complete for the ideal `(ℓ)` and every `ℓ`-divisible system `T` of étale sheaves of
`R`-modules on `X` whose torsion stages have finite cohomology, the limit cohomology
`lim_m H^q(X, T m)` is `ℓ`-adically complete and finitely generated over `R`, and the reduction
sequences are short exact. -/
theorem etaleAdicFiniteGenerationStatement (X : AlgebraicGeometry.Scheme.{u}) (R : Type u)
    [CommRing R] (ℓ : ℕ) [IsAdicComplete (Ideal.span {(ℓ : R)}) R]
    [HasDerivedCategory.{wS} (Langlands.Geometry.EtaleDerivedSections.ModuleSheaf X R)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} R)] :
    EtaleAdicFiniteGenerationStatement.{u, wS, wR} X R ℓ := by
  intro T hfin
  have hSE : ∀ r q, (etaleReductionSequence X R T r q).ShortExact := fun r q =>
    etaleReductionSequence_shortExact X R T
      (MittagLefflerLimit.mittagLefflerShortExactLimitStatement R) r q (hfin · q)
  refine ⟨fun q => ?_, hSE⟩
  intro H
  have hF := fun r x => adicCohomology_π_eq_zero_iff X R T (hSE r q) x
  have hcomp : IsAdicComplete (Ideal.span {(ℓ : R)})
      ((EtaleAdicCohomology.adicCohomology X R q).obj T.tower) :=
    isAdicComplete_limit (ℓ : R) (T.tower ⋙ Langlands.Geometry.EtaleDerivedSections.cohomology X R q) hF
  have : Finite ((EtaleAdicCohomology.adicCohomology X R q).obj T.tower ⧸
      (Ideal.span {(ℓ : R)} • ⊤ :
        Submodule R ((EtaleAdicCohomology.adicCohomology X R q).obj T.tower))) :=
    have : Finite ((T.tower ⋙ Langlands.Geometry.EtaleDerivedSections.cohomology X R q).obj
        (op 1)) := hfin 1 q
    finite_quotient_limit (ℓ : R) (T.tower ⋙ Langlands.Geometry.EtaleDerivedSections.cohomology X R q) hF
  exact ⟨hcomp, finite_of_finite_quotient (ℓ : R)⟩

end Langlands.Cohomology.DivisibleSystem
