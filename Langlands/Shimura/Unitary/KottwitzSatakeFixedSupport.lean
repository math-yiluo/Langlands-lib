import Langlands.Shimura.Unitary.KottwitzMinusculeSupport

/-! # Frobenius-fixed exponents of the normalized Satake transform -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual LevelHecke

/-- The lattice of cocharacters fixed by the given permutation of CM labels. -/
def fixedCocharacterLattice {E : Type u} [Field E] {n : ℕ} (F : CMPerm (E →+* ℝ)) :
    AddSubgroup (Cocharacter E n) :=
  (cocharPullback n F).eqLocus (AddMonoidHom.id _)

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {S : Type uS} [Field S] [Algebra ℚ S]
variable {C : GeometricChart c θ} {e : S →ₐ[ℚ] PadicAlgCl p}

/-- A cocharacter realized over a coefficient field fixed by a Frobenius power is
itself fixed by that power. -/
theorem IsCocharacterPoint.frobenius_fixed (hn : 0 < n) {r : ℕ}
    (he : ∀ s, (geometricFrobenius p ^ r) (e s) = e s)
    {a : Cocharacter E n} {t : σ.rationalInvolution.Points S}
    (ht : IsCocharacterPoint hΦ C e a t) :
    a ∈ fixedCocharacterLattice (frobeniusCMPerm hΦ θ ^ r) := by
  change cocharPullback n (frobeniusCMPerm hΦ θ ^ r) a = a
  apply (labelledExponent_frobenius_iff hΦ r a).mpr
  intro i k
  let γ := geometricFrobenius p ^ r
  let x : S ⊗[ℚ] A := t.1.1.val
  have hcomp : (γ.toAlgHom.restrictScalars ℚ).comp e = e := AlgHom.ext he
  have hcoords := C.coordinates_galois hn γ (AlgebraInvolution.changeCoefficients e x) i k k
  rw [← AlgHom.comp_apply, ← AlgebraInvolution.changeCoefficients_comp, hcomp] at hcoords
  have hperm : GeometricChart.galoisCMEmbeddingPerm (θ := θ) γ = frobeniusPerm K p θ ^ r := by
    rw [show γ = geometricFrobenius p ^ r from rfl, map_pow,
      GeometricChart.galoisCMEmbeddingPerm_frobenius]
  rw [hperm] at hcoords
  change pointMatrices C e t ((frobeniusPerm K p θ ^ r) i) k k =
    γ (pointMatrices C e t i k k) at hcoords
  simp only [cocharacterPoint_coordinates hΦ C e ht, Matrix.diagonal_apply_eq,
    map_zpow₀, map_natCast] at hcoords
  have hnorm := congrArg norm hcoords
  simp only [norm_zpow] at hnorm
  exact zpow_right_injective₀ (prime_norm_pos_lt_one (p := p)).1
    (prime_norm_pos_lt_one (p := p)).2.ne hnorm

/-- Each Iwasawa exponent is Frobenius-fixed when the coefficient field is. -/
theorem IwasawaExponents.exponent_frobenius_fixed
    {J : Subgroup (σ.rationalInvolution.Points S)}
    (I : IwasawaExponents (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e J)
    (hn : 0 < n) {r : ℕ} (he : ∀ s, (geometricFrobenius p ^ r) (e s) = e s)
    (q : σ.rationalInvolution.Points S ⧸ J) :
    I.exponent q ∈ fixedCocharacterLattice (frobeniusCMPerm hΦ θ ^ r) := by
  obtain ⟨_, _, ht, _, _⟩ := (I.exponent_spec q (I.exponent q)).mp rfl
  exact ht.frobenius_fixed hn he

/-- The transform has Frobenius-fixed support when the coefficient field is
fixed by the corresponding Frobenius power. -/
theorem satakeTransform_support_frobenius_fixed
    {J : Subgroup (σ.rationalInvolution.Points S)}
    (I : IwasawaExponents (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e J)
    (hn : 0 < n) {r : ℕ} (he : ∀ s, (geometricFrobenius p ^ r) (e s) = e s)
    (f : LevelHeckeAlgebra ℚ J) {a : Cocharacter E n}
    (ha : a ∈ (satakeTransform (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e r I f).support) :
    a ∈ fixedCocharacterLattice (frobeniusCMPerm hΦ θ ^ r) := by
  by_contra hnot
  apply Finsupp.mem_support_iff.mp ha
  rw [satakeTransform, Finsupp.sum_apply]
  change ∑ q ∈ f.val.support,
    (Finsupp.single (I.exponent q)
      ((f.val q : ℂ) * (Real.sqrt (p : ℝ) : ℂ) ^ (-(r : ℤ) * twoRhoPairing (I.exponent q)))) a = 0
  refine Finset.sum_eq_zero fun q _ => Finsupp.single_eq_of_ne' ?_
  intro hq
  exact hnot (hq ▸ I.exponent_frobenius_fixed hn he q)

/-- Every power of the geometric Frobenius fixes the embedded base field. -/
theorem geometricFrobenius_pow_baseEmbedding (r : ℕ) (s : BaseField p) :
    (geometricFrobenius p ^ r) (baseEmbedding p s) = baseEmbedding p s := by
  change (geometricFrobenius p ^ r)
      (algebraMap ℚ_[p] (PadicAlgCl p) (baseFieldEquiv p s)) =
    algebraMap ℚ_[p] (PadicAlgCl p) (baseFieldEquiv p s)
  exact AlgEquiv.commutes _ _

end Langlands.Shimura.KottwitzLocal
