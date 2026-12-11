import Langlands.Representation.RealReductive.ChamberCentralSymbols

/-! # Cofinite homogeneous symbols from a cofinite central ideal -/

noncomputable section

set_option autoImplicit false

universe u v w

open LieAlgebra Langlands.Algebra.UniversalEnveloping Langlands.Algebra.LieEnvelopingSymbol
open Langlands.Algebra.ParabolicCenterProjection

private theorem moduleFinite_quotient_span_powers {A J : Type*} [CommRing A] [Algebra ℂ A]
    [Finite J] (p : J → A) (e : J → ℕ)
    (hp : Module.Finite (Algebra.adjoin ℂ (Set.range p)) A) :
    Module.Finite ℂ (A ⧸ Ideal.span (Set.range (fun j => p j ^ e j))) := by
  let I := Ideal.span (Set.range (fun j => p j ^ e j))
  let S := Algebra.adjoin ℂ (Set.range p)
  let f := Ideal.Quotient.mkₐ ℂ I
  let T := S.map f
  let g : S →ₐ[ℂ] T := (f.comp S.val).codRestrict T fun a => ⟨a, a.property, rfl⟩
  have hS : S.val.Finite := (RingHom.finite_algebraMap (A := S) (B := A)).mpr hp
  have hf : f.Finite := AlgHom.Finite.of_surjective f Ideal.Quotient.mk_surjective
  have hcomp : (T.val.comp g).Finite := hf.comp hS
  let : Module.Finite T (A ⧸ I) :=
    (RingHom.finite_algebraMap (A := T) (B := A ⧸ I)).mp (AlgHom.Finite.of_comp_finite hcomp)
  have : Module.Finite ℂ T := by
    change Module.Finite ℂ ((Algebra.adjoin ℂ (Set.range p)).map f)
    rw [AlgHom.map_adjoin]
    refine Module.Finite.of_fg (fg_adjoin_of_finite ((Set.finite_range p).image f) ?_)
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨(Polynomial.X : Polynomial ℂ) ^ e j, Polynomial.monic_X.pow _, ?_⟩
    change (Polynomial.aeval (f (p j))) ((Polynomial.X : Polynomial ℂ) ^ e j) = 0
    rw [map_pow, Polynomial.aeval_X, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
  exact Module.Finite.trans T (A ⧸ I)

section Symbols

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {J : Type v} [Fintype J] [DecidableEq J] (c : Module.Basis J ℂ L)
  {l : List J} (hl : l.Nodup) (hall : ∀ j, j ∈ l)
  {A : Type w} [CommRing A] [Algebra ℂ A] (q : L →ₗ[ℂ] A)

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "F" => degreeFiltration ℂ L
local notation "σ" => radialPrincipalSymbol c hl hall q

private theorem radialPrincipalSymbol_pow {d : ℕ} {z : U} (hz : z ∈ F d) (n : ℕ) :
    z ^ n ∈ F (n * d) ∧ σ (n * d) (z ^ n) = (σ d z) ^ n := by
  induction n with
  | zero =>
    simp only [zero_mul, pow_zero]
    exact ⟨by simpa using algebraMap_mem_degreeFiltration ℂ L 1 0,
      by simp [radialPrincipalSymbol, symbol_one]⟩
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ z, pow_succ (σ d z)]
    exact ⟨mul_mem_degreeFiltration ℂ L ih.1 hz,
      (radialPrincipalSymbol_mul c hl hall q ih.1 hz).trans (congrArg (· * σ d z) ih.2)⟩

private theorem radialPrincipalSymbol_monic_aeval {d : ℕ} (hd : 0 < d)
    {z : U} (hz : z ∈ F d) {p : Polynomial ℂ} (hp : p.Monic) :
    p.aeval z ∈ F (p.natDegree * d) ∧
      σ (p.natDegree * d) (p.aeval z) = (σ d z) ^ p.natDegree := by
  have hpow (i : ℕ) : z ^ i ∈ F (i * d) ∧ σ (i * d) (z ^ i) = (σ d z) ^ i :=
    radialPrincipalSymbol_pow c hl hall q hz i
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul]
  refine ⟨Submodule.add_mem _ (Submodule.sum_mem _ ?_) (hpow _).1, ?_⟩
  · intro i hi
    exact Submodule.smul_mem _ _
      (degreeFiltration_mono ℂ L (Nat.mul_le_mul_right d (Finset.mem_range.mp hi).le) (hpow i).1)
  · rw [map_add, map_sum, (hpow _).2]
    suffices h : (∑ i ∈ Finset.range p.natDegree,
        σ (p.natDegree * d) (p.coeff i • z ^ i)) = 0 by rw [h, zero_add]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_smul, radialPrincipalSymbol_eq_zero_of_mem c hl hall q
      (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hi) hd) (hpow i).1, smul_zero]

end Symbols

private theorem exists_monic_positive_degree_aeval_mem {A : Type*} [CommRing A] [Algebra ℂ A]
    (J : Ideal A) (hJ : Module.Finite ℂ (A ⧸ J)) (x : A) :
    ∃ p : Polynomial ℂ, p.Monic ∧ 0 < p.natDegree ∧ p.aeval x ∈ J := by
  have : Module.Finite ℂ (A ⧸ J) := hJ
  let f := Ideal.Quotient.mkₐ ℂ J
  obtain ⟨p, hp, hzero⟩ : ∃ p : Polynomial ℂ, p.Monic ∧ p.aeval (f x) = 0 :=
    IsIntegral.of_finite ℂ (f x)
  refine ⟨p * Polynomial.X, hp.mul Polynomial.monic_X, ?_, ?_⟩
  · rw [Polynomial.natDegree_mul_X hp.ne_zero]
    exact Nat.succ_pos _
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f ((p * Polynomial.X).aeval x) = 0
    rw [← Polynomial.aeval_algHom_apply, map_mul, hzero, zero_mul]

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {I : Type w} (b : Module.Basis I ℝ P.splitPart) (hP : P.IsMinimal)

local notation "D" => (P.chamberGradingData hP)
local notation "𝔤ℂ" => R.complexLieAlgebra
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤ℂ
local notation "q" => (P.chamberSplitLinearSymbol b)

/-- The ideal generated by the indicated powers of the central split symbols. -/
def chamberCentralPowerIdeal (e : (D).LeadIndex → ℕ) : Ideal (MvPolynomial I ℂ) :=
  Ideal.span (Set.range (fun i => P.chamberCentralLeadForm b hP i ^ e i))

attribute [local instance] MvPolynomial.gradedAlgebra

theorem chamberCentralPowerIdeal_isHomogeneous [Fintype I] (e : (D).LeadIndex → ℕ) :
    (P.chamberCentralPowerIdeal b hP e).IsHomogeneous (MvPolynomial.homogeneousSubmodule I ℂ) := by
  apply Ideal.homogeneous_span
  rintro _ ⟨i, rfl⟩
  exact ⟨(D).leadDegree i * e i, (P.chamberCentralLeadForm_isHomogeneous b hP i).pow (e i)⟩

/-- Every cofinite central ideal contains elements whose homogeneous split symbols generate
an ideal of finite codimension. -/
theorem exists_cofinite_chamberCentralRelations
    (J : Ideal R.envelopingCenter) (hJ : Module.Finite ℂ (R.envelopingCenter ⧸ J))
    {l : List (D).ι} (hl : l.Nodup) (hall : ∀ j, j ∈ l) :
    ∃ (e : (D).LeadIndex → ℕ) (z : (D).LeadIndex → R.envelopingCenter),
      (∀ i, 0 < e i) ∧
      (∀ i, z i ∈ J ∧ (z i : U) ∈ degreeFiltration ℂ 𝔤ℂ (e i * (D).leadDegree i) ∧
        radialPrincipalSymbol (D).basis hl hall q (e i * (D).leadDegree i) (z i : U) =
          P.chamberCentralLeadForm b hP i ^ e i) ∧
      Module.Finite ℂ (MvPolynomial I ℂ ⧸ P.chamberCentralPowerIdeal b hP e) := by
  let S := Subalgebra.center ℂ U
  let s (i : (D).LeadIndex) : S := (D).leadElement i
  choose p hp he hmem using
    fun i => exists_monic_positive_degree_aeval_mem (A := S) J hJ (s i)
  let e (i : (D).LeadIndex) := (p i).natDegree
  refine ⟨e, fun i => (p i).aeval (s i), he, ?_, ?_⟩
  · intro i
    refine ⟨hmem i, ?_⟩
    have hd : 0 < (D).leadDegree i := by cases i <;> simp [GradingData.leadDegree]
    have h := radialPrincipalSymbol_monic_aeval (D).basis hl hall q hd
      ((D).leadElement_mem i) (hp i)
    change S.val ((p i).aeval (s i)) ∈ _ ∧
      radialPrincipalSymbol (D).basis hl hall q _ (S.val ((p i).aeval (s i))) = _
    rw [← Polynomial.aeval_algHom_apply, ← P.radialPrincipalSymbol_leadElement b hP hl hall]
    exact h
  · exact moduleFinite_quotient_span_powers (P.chamberCentralLeadForm b hP) e
      (P.moduleFinite_chamberCentralLeadForm b hP)

end Langlands.RealReductive.ParabolicPair
