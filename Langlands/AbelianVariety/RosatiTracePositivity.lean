import Langlands.AbelianVariety.FiniteField.EndomorphismCharacteristicPolynomial
import Langlands.AlgebraicGeometry.Picard.MumfordRosatiEulerDegreeAssembly
import Langlands.AlgebraicGeometry.Picard.NonzeroEndomorphismMixedEulerPositiveProof
import Langlands.AlgebraicGeometry.Picard.RosatiZeroDimension
import Langlands.AbelianScheme.Tate.PrimeToPIntegralLatticeReflection
import Langlands.AbelianScheme.Tate.TwoPowerTorsionDensityReduction

/-! # Positivity of the Rosati involution at a prime invertible in the field -/

noncomputable section

universe u

open Polynomial CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianVariety.RosatiTrace

open Langlands.AbelianScheme Langlands.AbelianScheme.Rosati
open Langlands.AbelianScheme.Rosati.MumfordTraceReduction
open Langlands.AbelianScheme.EndomorphismEulerDegree
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
  Langlands.AlgebraicGeometry.Modules Langlands.AlgebraicGeometry.Modules.DerivedSections

section Trace

variable {K : Type u} [Field K] (A : AbelianScheme (Spec (.of K)))

/-- The trace of a rational endomorphism on the rational `ℓ`-adic Tate module at the
algebraic closure of the base field. -/
def closureTrace (ℓ : ℕ) [Fact ℓ.Prime] (a : End0 A) : ℚ_[ℓ] :=
  LinearMap.trace ℚ_[ℓ] _
    (Tate.PrimeAdic.rationalEndAction (Scheme.specAlgebraicClosure K) ℓ A a)

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem closureTrace_add (a b : End0 A) :
    closureTrace A ℓ (a + b) = closureTrace A ℓ a + closureTrace A ℓ b := by
  simp only [closureTrace, map_add]

theorem closureTrace_smul (q : ℚ) (a : End0 A) :
    closureTrace A ℓ (q • a) = algebraMap ℚ ℚ_[ℓ] q * closureTrace A ℓ a := by
  simp only [closureTrace, map_smul]
  rw [← algebraMap_smul ℚ_[ℓ] q, map_smul, smul_eq_mul]

/-- The rational `ℓ`-adic Tate module at the algebraic closure has dimension `2g`. -/
theorem rationalTate_rank {g : ℕ} (hg : A.HasRelativeDimension g) (hℓ : (ℓ : K) ≠ 0) :
    FiniteDimensional ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure K) ℓ) ∧
      Module.finrank ℚ_[ℓ]
        (Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure K) ℓ) = 2 * g := by
  have hu : IsUnit (ℓ : Γ(Spec (.of K), ⊤)) := by
    simpa using hℓ.isUnit.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  exact (Tate.PrimeAdic.geometricPrimeAdicRank _ A g hg ℓ hu
    (AlgebraicClosure K) (Scheme.specAlgebraicClosure K).hom).2

theorem closureTrace_one {g : ℕ} (hg : A.HasRelativeDimension g) (hℓ : (ℓ : K) ≠ 0) :
    closureTrace A ℓ 1 = 2 * g := by
  have := (rationalTate_rank A ℓ hg hℓ).1
  rw [closureTrace, map_one, LinearMap.trace_one, (rationalTate_rank A ℓ hg hℓ).2]
  push_cast
  ring

/-- On an integral endomorphism the rational action is its Tate map. -/
theorem rationalEndAction_homToHom0 (T : Over (Spec (.of K))) (α : A ⟶ A) :
    Tate.PrimeAdic.rationalEndAction T ℓ A (CategoryTheory.End.of (homToHom0 α)) =
      Tate.PrimeAdic.rationalMap T ℓ α := by
  rw [Tate.PrimeAdic.rationalEndAction_apply, homToHom0_apply,
    Tate.PrimeAdic.rationalHomMap_tmul, one_smul]

/-- An endomorphism whose Tate determinant is nonzero is an isogeny, and its degree at
every point is that determinant. -/
theorem isIsogeny_of_det_ne_zero {g : ℕ} (hg : A.HasRelativeDimension g) (hℓ : (ℓ : K) ≠ 0)
    (α : A ⟶ A)
    (hα : LinearMap.det (Tate.PrimeAdic.rationalMap (Scheme.specAlgebraicClosure K) ℓ α) ≠ 0) :
    IsIsogeny α ∧ ∀ y : A.X.left, (((hom α).finrank y : ℕ) : ℚ_[ℓ]) =
      LinearMap.det (Tate.PrimeAdic.rationalMap (Scheme.specAlgebraicClosure K) ℓ α) := by
  have hiso : IsIsogeny α := by
    by_contra h
    apply hα
    rw [← endomorphismEulerDegree_eq_tateDet hg hℓ α,
      endomorphismEulerDegree_eq_zero_of_not_isogeny hg α h]
    simp
  refine ⟨hiso, fun y => ?_⟩
  rw [← endomorphismEulerDegree_eq_tateDet hg hℓ α, endomorphismEulerDegree_isogeny hg α hiso y]
  push_cast
  rfl

end Trace

section Key

set_option backward.isDefEq.respectTransparency false

variable (P : Prerequisites.{u}) {K : Type u} [Field K]
  {A : AbelianScheme (Scheme.Spec.obj (Opposite.op (CommRingCat.of K)))}
  (W : DualData A) (hadd : W.Additivity P) (lam : A ⟶ W.dual P)

variable [HasRationalInverse P W lam]

/-- A nonzero integral multiple of the rational inverse of `lam`, as an actual homomorphism
whose composite with `lam` is multiplication by that integer. -/
theorem exists_integral_inverse :
    ∃ (N : ℤ) (μ : W.dual P ⟶ A), N ≠ 0 ∧
      homToHom0 μ = N • polarizationInverse P W lam ∧ μ ≫ lam = N • 𝟙 (W.dual P) := by
  obtain ⟨n, hn, μ, hμ⟩ :=
    Langlands.Rationalization.exists_integral_multiple (polarizationInverse P W lam)
  have hμ' : homToHom0 μ = n • polarizationInverse P W lam := hμ
  refine ⟨n, μ, hn, hμ', ?_⟩
  apply Tate.ofHom_injective_of_multiplicationIsogeny
  change homToHom0 (μ ≫ lam) = homToHom0 (n • 𝟙 (W.dual P))
  rw [← comp0_homToHom0, hμ', map_zsmul (comp0 _ _ _), LinearMap.smul_apply,
    inverse_comp_polarization, map_zsmul homToHom0, homToHom0_id]

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Determinant of the Tate map of `(n • lam + f ≫ lam ≫ f^∨) ≫ μ` at the algebraic
closure. -/
theorem det_comp_inverse (g : ℕ)
    [FiniteDimensional ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure K) ℓ)]
    (hrank : Module.finrank ℚ_[ℓ]
      (Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure K) ℓ) = 2 * g)
    (N : ℤ) (μ : W.dual P ⟶ A) (hμ : homToHom0 μ = N • polarizationInverse P W lam)
    (f : A ⟶ A) (n : ℕ) :
    LinearMap.det (Tate.PrimeAdic.rationalMap (Scheme.specAlgebraicClosure K) ℓ
        ((n • lam + (f ≫ lam ≫ dualMap P W f : A ⟶ W.dual P)) ≫ μ)) =
      (N : ℚ_[ℓ]) ^ (2 * g) * (LinearMap.charpoly
        (-Tate.PrimeAdic.rationalEndAction (Scheme.specAlgebraicClosure K) ℓ A
          (involution P W hadd lam (CategoryTheory.End.of (homToHom0 f)) *
            endToEnd0 A (CategoryTheory.End.of f)))).eval (n : ℚ_[ℓ]) := by
  rw [← rationalEndAction_homToHom0, homToHom0_comp_inverse P W hadd lam N μ hμ f n, map_smul,
    map_add, map_natCast, eval_charpoly_neg, map_natCast (algebraMap ℚ_[ℓ] _), ← hrank,
    ← LinearMap.det_smul]
  congr 1

end Key

section Identity

set_option backward.isDefEq.respectTransparency false

variable (P : Prerequisites.{u}) (K : Type u) [Field K] [IsAlgClosed K]
  (A : AbelianScheme (Scheme.Spec.obj (Opposite.op (CommRingCat.of K))))
  (W : DualData A) (hadd : W.Additivity P) (lam : A ⟶ W.dual P)
  [HasRationalInverse P W lam]
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- The key identity at a prime `ℓ` invertible in the field: twice the subleading
coefficient of the Euler polynomial of `f^* L` equals its top coefficient times the
`ℓ`-adic trace of `f† f`. -/
theorem key_identity (hℓ : (ℓ : K) ≠ 0) (g : ℕ) (hg : 0 < g) (hA : A.HasRelativeDimension g)
    (h : AmpleMumfordIsogeny.AmpleMumfordPresentation P K A W lam) (f : A ⟶ A) :
    2 * algebraMap ℚ ℚ_[ℓ] ((coherentEulerPolynomial A.X.hom
        ((LineBundle.pullback (hom f)).obj h.L).obj (hasFiniteAffineSections_lineBundle _)
          h.L g).coeff (g - 1)) =
      algebraMap ℚ ℚ_[ℓ] ((coherentEulerPolynomial A.X.hom
        ((LineBundle.pullback (hom f)).obj h.L).obj (hasFiniteAffineSections_lineBundle _)
          h.L g).coeff g) *
        closureTrace A ℓ (involution P W hadd lam (CategoryTheory.End.of (homToHom0 f)) *
          endToEnd0 A (CategoryTheory.End.of f)) := by
  obtain ⟨hfin, hrank⟩ := rationalTate_rank A ℓ hA hℓ
  obtain ⟨N, μ, hN, hμ, hμlam⟩ := exists_integral_inverse P W lam
  obtain ⟨n₀, hn₀⟩ := MumfordPicardClass.eulerDegree P K A W lam h.L h.B h.evaluationB h.M
    h.evaluation h.isAmple h.hom_eq f
  have hn₀' : ∀ n : ℕ, n₀ ≤ n →
      IsIsogeny (n • lam + (f ≫ lam ≫ dualMap P W f : A ⟶ W.dual P)) ∧
        ∀ y : (W.dual P).X.left,
          ((hom (n • lam + (f ≫ lam ≫ dualMap P W f : A ⟶ W.dual P))).finrank y : ℚ) =
            coherentEulerSequence A.X.hom ((LineBundle.pullback (hom f)).obj h.L).obj
              (hasFiniteAffineSections_lineBundle _) h.L n ^ 2 := hn₀
  obtain ⟨heval, htop, -⟩ := euler_facts A.X.hom g hA h.L ((LineBundle.pullback (hom f)).obj h.L)
  obtain ⟨z₀⟩ := nonempty_left A
  obtain ⟨y₁⟩ := nonempty_left (W.dual P)
  have hlam : IsIsogeny lam := h.isIsogeny
  set T := Tate.PrimeAdic.rationalEndAction (Scheme.specAlgebraicClosure K) ℓ A
    (involution P W hadd lam (CategoryTheory.End.of (homToHom0 f)) *
      endToEnd0 A (CategoryTheory.End.of f)) with hT
  set D := LinearMap.charpoly (-T) with hD
  set Q := coherentEulerPolynomial A.X.hom ((LineBundle.pullback (hom f)).obj h.L).obj
    (hasFiniteAffineSections_lineBundle _) h.L g with hQ
  have hD0 : D ≠ 0 := (LinearMap.charpoly_monic _).ne_zero
  have hNne : (N : ℚ_[ℓ]) ^ (2 * g) ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr hN)
  have hNdet : LinearMap.det (Tate.PrimeAdic.rationalMap (Scheme.specAlgebraicClosure K) ℓ
      (N • 𝟙 A)) = (N : ℚ_[ℓ]) ^ (2 * g) := by
    rw [← rationalEndAction_homToHom0, map_zsmul homToHom0, homToHom0_id,
      show CategoryTheory.End.of (N • id0 A) = N • (1 : End0 A) from rfl, map_zsmul, map_one,
      ← Int.cast_smul_eq_zsmul ℚ_[ℓ], LinearMap.det_smul, map_one, mul_one, hrank]
  obtain ⟨hNiso, hNrk⟩ := isIsogeny_of_det_ne_zero A ℓ hA hℓ (N • 𝟙 A) (by rw [hNdet]; exact hNne)
  have hpoly : C (1 : ℚ_[ℓ]) * (Q.map (algebraMap ℚ ℚ_[ℓ])) ^ 2 =
      C (((hom lam).finrank y₁ : ℕ) : ℚ_[ℓ]) * D := by
    classical
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : (Set.range (fun m : ℕ => ((n₀ + m : ℕ) : ℚ_[ℓ]))).Infinite :=
      Set.infinite_range_of_injective (Nat.cast_injective.comp (add_right_injective n₀))
    refine (hinf.sdiff (Finset.finite_toSet D.roots.toFinset)).mono ?_
    rintro _ ⟨⟨m, rfl⟩, hm⟩
    have hDn : D.eval ((n₀ + m : ℕ) : ℚ_[ℓ]) ≠ 0 := fun h0 =>
      hm (by simpa [Multiset.mem_toFinset, mem_roots hD0, IsRoot] using h0)
    obtain ⟨hiso, hrk⟩ := hn₀' (n₀ + m) (Nat.le_add_right _ _)
    set φ : A ⟶ W.dual P := (n₀ + m : ℕ) • lam + (f ≫ lam ≫ dualMap P W f : A ⟶ W.dual P)
      with hφ
    have hdet : LinearMap.det (Tate.PrimeAdic.rationalMap (Scheme.specAlgebraicClosure K) ℓ
        (φ ≫ μ)) = (N : ℚ_[ℓ]) ^ (2 * g) * D.eval ((n₀ + m : ℕ) : ℚ_[ℓ]) :=
      det_comp_inverse P W hadd lam ℓ g hrank N μ hμ f (n₀ + m)
    obtain ⟨hβiso, hβrk⟩ := isIsogeny_of_det_ne_zero A ℓ hA hℓ (φ ≫ μ)
      (by rw [hdet]; exact mul_ne_zero hNne hDn)
    have hcomm : (φ ≫ μ) ≫ lam = (N • 𝟙 A) ≫ φ := by
      rw [Category.assoc, hμlam, Preadditive.comp_zsmul, Category.comp_id,
        Preadditive.zsmul_comp, Category.id_comp]
    have h1 := finrank_comp_of_isIsogeny (φ ≫ μ) lam hβiso hlam _
      (fun y => finrank_eq_of_isIsogeny (φ ≫ μ) hβiso y z₀) y₁ y₁
    have h2 := finrank_comp_of_isIsogeny (N • 𝟙 A) φ hNiso hiso _
      (fun y => finrank_eq_of_isIsogeny (N • 𝟙 A) hNiso y z₀) y₁ y₁
    rw [hcomm, h2] at h1
    have h3 : (((hom (N • 𝟙 A)).finrank z₀ * (hom φ).finrank y₁ : ℕ) : ℚ_[ℓ]) =
        (((hom (φ ≫ μ)).finrank z₀ * (hom lam).finrank y₁ : ℕ) : ℚ_[ℓ]) := by
      rw [h1]
    push_cast at h3
    rw [hNrk z₀, hβrk z₀, hNdet, hdet] at h3
    have hφrk : (((hom φ).finrank y₁ : ℕ) : ℚ_[ℓ]) =
        algebraMap ℚ ℚ_[ℓ] (coherentEulerSequence A.X.hom
          ((LineBundle.pullback (hom f)).obj h.L).obj (hasFiniteAffineSections_lineBundle _)
            h.L (n₀ + m) ^ 2) := by
      rw [← hrk y₁, map_natCast]
    show Polynomial.eval ((n₀ + m : ℕ) : ℚ_[ℓ]) _ = Polynomial.eval ((n₀ + m : ℕ) : ℚ_[ℓ]) _
    rw [eval_mul, eval_C, eval_pow, Polynomial.eval_map, ← map_natCast (algebraMap ℚ ℚ_[ℓ]) (n₀ + m),
      eval₂_at_apply, heval, eval_mul, eval_C, one_mul, ← map_pow, ← hφrk, map_natCast]
    apply mul_left_cancel₀ hNne
    linear_combination h3
  have hd : (((hom lam).finrank y₁ : ℕ) : ℚ_[ℓ]) ≠ 0 := by
    intro h0
    rw [h0, C_0, zero_mul, C_1, one_mul, pow_eq_zero_iff two_ne_zero] at hpoly
    have hc := congrArg (fun p => p.coeff g) hpoly
    simp only [coeff_map, coeff_zero, map_eq_zero_iff _ (algebraMap ℚ ℚ_[ℓ]).injective] at hc
    rw [htop] at hc
    exact (lineBundleEulerPolynomial_topCoeff_pos A.X.hom g hA inferInstance h.L
      h.isAmple).ne' hc
  have hkey := two_mul_coeff_pred_eq hg hd (LinearMap.charpoly_monic _)
    (by rw [LinearMap.charpoly_natDegree, hrank])
    (Polynomial.natDegree_map_le.trans (coherentEulerPolynomial_natDegree_le _ _ _ _ _)) hpoly
  rw [Polynomial.coeff_map, Polynomial.coeff_map, nextCoeff_charpoly_neg] at hkey
  exact hkey

/-- The trace formula at a prime `ℓ` invertible in the field: the top coefficient of the
Euler polynomial of `L` times the `ℓ`-adic trace of `f† f` is twice the mixed Euler
coefficient of `L` and `f^* L`. -/
theorem trace_formula (hℓ : (ℓ : K) ≠ 0) (g : ℕ) (hg : 0 < g) (hA : A.HasRelativeDimension g)
    (h : AmpleMumfordIsogeny.AmpleMumfordPresentation P K A W lam) (f : A ⟶ A) :
    algebraMap ℚ ℚ_[ℓ] ((lineBundleEulerPolynomial A.X.hom h.L g).coeff g) *
        closureTrace A ℓ (involution P W hadd lam (CategoryTheory.End.of (homToHom0 f)) *
          endToEnd0 A (CategoryTheory.End.of f)) =
      algebraMap ℚ ℚ_[ℓ] (2 * mixedLineBundleEulerCoefficient A.X.hom h.L
        ((LineBundle.pullback (hom f)).obj h.L) g) := by
  have hkf := key_identity P K A W hadd lam ℓ hℓ g hg hA h f
  have hk1 := key_identity P K A W hadd lam ℓ hℓ g hg hA h (𝟙 A)
  obtain ⟨-, htopf, hmixf⟩ :=
    euler_facts A.X.hom g hA h.L ((LineBundle.pullback (hom f)).obj h.L)
  obtain ⟨-, htop1, hmix1⟩ :=
    euler_facts A.X.hom g hA h.L ((LineBundle.pullback (hom (𝟙 A))).obj h.L)
  have hβ1 : involution P W hadd lam (CategoryTheory.End.of (homToHom0 (𝟙 A))) *
      endToEnd0 A (CategoryTheory.End.of (𝟙 A)) = 1 := by
    rw [show endToEnd0 A (CategoryTheory.End.of (𝟙 A)) = 1 from map_one (endToEnd0 A), mul_one,
      homToHom0_id, involution_apply]
    have hd : (W.dual0 P hadd (CategoryTheory.End.of (id0 A))).asHom = id0 (W.dual P) :=
      dualHom0_id _ _ _ _ _ _ _ _ _ _ _ hadd
    rw [hd, comp0_id0, polarization_comp_inverse]
    rfl
  rw [hβ1, closureTrace_one A ℓ hA hℓ, htop1] at hk1
  have hq1 : (coherentEulerPolynomial A.X.hom ((LineBundle.pullback (hom (𝟙 A))).obj h.L).obj
      (hasFiniteAffineSections_lineBundle _) h.L g).coeff (g - 1) =
        g * (lineBundleEulerPolynomial A.X.hom h.L g).coeff g := by
    apply (algebraMap ℚ ℚ_[ℓ]).injective
    rw [map_mul, map_natCast]
    linear_combination hk1 / 2
  have hmixid : mixedLineBundleEulerCoefficient A.X.hom h.L
      ((LineBundle.pullback (hom (𝟙 A))).obj h.L) g =
        g * (lineBundleEulerPolynomial A.X.hom h.L g).coeff g :=
    (mixed_pullback_id A.X.hom h.L g).trans (mixed_self_eq A.X.hom g hg hA h.L)
  have hp : (lineBundleEulerPolynomial A.X.hom h.L g).coeff (g - 1) = 0 := by
    rw [hmixid, hq1] at hmix1
    linarith
  rw [hmixf, hp, sub_zero, map_mul, map_ofNat, hkf, htopf]

/-- **Positivity of the Rosati involution** at a prime `ℓ` invertible in the field: for a
polarization given by an ample line bundle, the `ℓ`-adic trace of `a† a` is a positive
rational number for every nonzero `a`. -/
theorem trace_involution_mul_self_pos (hℓ : (ℓ : K) ≠ 0)
    (h : AmpleMumfordIsogeny.AmpleMumfordPresentation P K A W lam) (a : End0 A) (ha : a ≠ 0) :
    ∃ r : ℚ, 0 < r ∧ algebraMap ℚ ℚ_[ℓ] r = closureTrace A ℓ (involution P W hadd lam a * a) := by
  obtain ⟨g, hA⟩ := Tate.exists_hasRelativeDimension A
  obtain ⟨n, hn, α, hα⟩ := Langlands.Rationalization.exists_integral_multiple a.asHom
  have hα₀ : endToEnd0 A (CategoryTheory.End.of α) = (n : ℚ) • a := by
    rw [endToEnd0_apply, Int.cast_smul_eq_zsmul]
    apply CategoryTheory.End.ext
    exact hα
  have hα0 : α ≠ 0 := by
    rintro rfl
    apply ha
    have h0 : (n : ℚ) • a = 0 := by rw [← hα₀]; exact map_zero (endToEnd0 A)
    exact (smul_eq_zero.mp h0).resolve_left (Int.cast_ne_zero.mpr hn)
  obtain ⟨d, rfl⟩ : ∃ d, g = d + 1 := by
    rcases g with _ | d
    · exact absurd (hom_eq_zero_of_relativeDimension_zero hA α) hα0
    · exact ⟨d, rfl⟩
  have hmix := mixedLineBundleEulerCoefficient_pos_pullback A d hA h.L h.isAmple α hα0
  have htop := lineBundleEulerPolynomial_topCoeff_pos A.X.hom (d + 1) hA inferInstance h.L
    h.isAmple
  have ht := trace_formula P K A W hadd lam ℓ hℓ (d + 1) d.succ_pos hA h α
  have hβ : involution P W hadd lam (CategoryTheory.End.of (homToHom0 α)) *
      endToEnd0 A (CategoryTheory.End.of α) =
        ((n : ℚ) * (n : ℚ)) • (involution P W hadd lam a * a) := by
    rw [show CategoryTheory.End.of (homToHom0 α) = endToEnd0 A (CategoryTheory.End.of α) from
      rfl, hα₀, map_smul, smul_mul_smul_comm]
  rw [hβ, closureTrace_smul] at ht
  have hnn : (0 : ℚ) < n * n := mul_self_pos.mpr (Int.cast_ne_zero.mpr hn)
  refine ⟨2 * mixedLineBundleEulerCoefficient A.X.hom h.L
      ((LineBundle.pullback (hom α)).obj h.L) (d + 1) /
        ((lineBundleEulerPolynomial A.X.hom h.L (d + 1)).coeff (d + 1) * (n * n)),
    by positivity, ?_⟩
  have h1 : algebraMap ℚ ℚ_[ℓ] ((lineBundleEulerPolynomial A.X.hom h.L (d + 1)).coeff (d + 1))
      ≠ 0 := by
    rw [_root_.map_ne_zero]
    exact htop.ne'
  have h2 : algebraMap ℚ ℚ_[ℓ] ((n : ℚ) * n) ≠ 0 := by
    rw [_root_.map_ne_zero]
    exact hnn.ne'
  rw [map_div₀, ← ht, map_mul (algebraMap ℚ ℚ_[ℓ]) _ ((n : ℚ) * n)]
  field_simp

end Identity

end Langlands.AbelianVariety.RosatiTrace
