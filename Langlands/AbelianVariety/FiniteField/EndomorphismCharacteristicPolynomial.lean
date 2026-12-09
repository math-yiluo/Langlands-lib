import Langlands.AbelianVariety.FiniteField.IsogenyDegreeTateDeterminant
import Langlands.AbelianScheme.EndomorphismEulerDegree
import Langlands.AlgebraicGeometry.Picard.MumfordRosatiMixedEulerTraceReduction
import Langlands.Algebra.DegreeDeterminant.DetComparison
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Polynomial.IsIntegral
import WeilConjectures.AlgebraicGeometry.GeometricFrobenius

/-! # The common characteristic polynomial on the rational Tate modules -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

open EndomorphismEulerDegree Langlands.Algebra.DegreeDeterminant Rosati.MumfordTraceReduction

variable {k : Type u} [Field k] {A : AbelianScheme (Spec (.of k))}

/-- The action of integral endomorphisms on the rational Tate module at the algebraic closure. -/
def rationalTateIntegralEndAction (ℓ : ℕ) [Fact ℓ.Prime] :
    End A →+* Module.End ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure k) ℓ) :=
  (Tate.PrimeAdic.rationalEndAction (Scheme.specAlgebraicClosure k) ℓ A).toRingHom.comp (endToEnd0 A)

@[simp] theorem rationalTateIntegralEndAction_apply (ℓ : ℕ) [Fact ℓ.Prime] (f : End A) :
    rationalTateIntegralEndAction ℓ f =
      Tate.PrimeAdic.rationalMap (Scheme.specAlgebraicClosure k) ℓ f.asHom := by
  change Tate.PrimeAdic.rationalEndAction (Scheme.specAlgebraicClosure k) ℓ A (endToEnd0 A f) = _
  rw [endToEnd0_apply, Tate.PrimeAdic.rationalEndAction_apply, homToHom0_apply,
    Tate.PrimeAdic.rationalHomMap_tmul, one_smul]

private theorem natCast_ne_zero_closure {ℓ : ℕ} (hℓ : (ℓ : k) ≠ 0) :
    (ℓ : AlgebraicClosure k) ≠ 0 := by
  simpa only [map_natCast, map_zero] using (algebraMap k (AlgebraicClosure k)).injective.ne hℓ

private theorem rationalTateAtClosure_rank {g ℓ : ℕ} [Fact ℓ.Prime]
    (hg : A.HasRelativeDimension g) (hℓ : (ℓ : k) ≠ 0) :
    Module.Finite ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure k) ℓ) ∧
      Module.finrank ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure k) ℓ) = 2 * g := by
  have hu : IsUnit (ℓ : Γ(Spec (.of k), ⊤)) := by
    simpa using hℓ.isUnit.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  exact (Tate.PrimeAdic.geometricPrimeAdicRank _ A g hg ℓ hu
    (AlgebraicClosure k) (Scheme.specAlgebraicClosure k).hom).2

/-- At any invertible prime the rational Tate module at the algebraic closure is finite
dimensional. -/
theorem rationalTateAtClosure_finite {g ℓ : ℕ} [Fact ℓ.Prime]
    (hg : A.HasRelativeDimension g) (hℓ : (ℓ : k) ≠ 0) :
    Module.Finite ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure k) ℓ) :=
  (rationalTateAtClosure_rank hg hℓ).1

private theorem degreeData_tate {g ℓ : ℕ} [Fact ℓ.Prime]
    (hg : A.HasRelativeDimension g) (hℓ : (ℓ : k) ≠ 0)
    (b : Module.Basis (Fin (2 * g)) ℚ_[ℓ]
      (Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure k) ℓ)) :
    DegreeData ((LinearMap.toMatrixAlgEquiv b).toRingHom.comp (rationalTateIntegralEndAction ℓ))
      (fun f : End A => endomorphismEulerDegree A g f.asHom)
      (fun f : End A => IsIsogeny f.asHom) := by
  obtain ⟨hδiso, hδline⟩ := endomorphismEulerDegree_spec hg
  let ρ := (LinearMap.toMatrixAlgEquiv b).toRingHom.comp (rationalTateIntegralEndAction ℓ)
  have hdet (f : End A) : (ρ f).det =
      LinearMap.det (Tate.PrimeAdic.rationalMap (Scheme.specAlgebraicClosure k) ℓ f.asHom) := by
    rw [← rationalTateIntegralEndAction_apply]
    exact LinearMap.det_toMatrix b (rationalTateIntegralEndAction ℓ f)
  obtain ⟨y⟩ := nonempty_left A
  have hℓ' := natCast_ne_zero_closure hℓ
  change DegreeData ρ _ _
  refine { line := fun f g => hδline f.asHom g.asHom, mul := ?_, norm := ?_, zero := ?_ }
  · intro f g hf hg
    change endomorphismEulerDegree A _ (g.asHom ≫ f.asHom) =
      endomorphismEulerDegree A _ f.asHom * endomorphismEulerDegree A _ g.asHom
    rw [hδiso _ (hg.comp hf) y, hδiso _ hf y, hδiso _ hg y,
      finrank_comp_of_isIsogeny g.asHom f.asHom hg hf ((hom g.asHom).finrank y)
        (fun z => finrank_eq_of_isIsogeny g.asHom hg z y) y y]
    push_cast
    ring
  · intro f hf
    rw [hdet, hδiso _ hf y]
    push_cast
    exact norm_degree_eq_norm_det ℓ (Scheme.specAlgebraicClosure k).hom hℓ' f.asHom hf y
  · intro f hf
    rw [hdet]
    exact det_eq_zero_of_not_isogeny ℓ (Scheme.specAlgebraicClosure k).hom hℓ' f.asHom hf

/-- The Euler degree becomes the determinant on the rational Tate module at every
invertible prime. On isogenies the Euler degree is the finite flat rank. -/
theorem endomorphismEulerDegree_eq_tateDet {g ℓ : ℕ} [Fact ℓ.Prime]
    (hg : A.HasRelativeDimension g) (hℓ : (ℓ : k) ≠ 0) (f : A ⟶ A) :
    (endomorphismEulerDegree A g f : ℚ_[ℓ]) =
      LinearMap.det (Tate.PrimeAdic.rationalMap (Scheme.specAlgebraicClosure k) ℓ f) := by
  obtain ⟨hfin, hrank⟩ := rationalTateAtClosure_rank hg hℓ
  let b := Module.finBasisOfFinrankEq ℚ_[ℓ]
    (Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure k) ℓ) hrank
  let F := rationalTateIntegralEndAction ℓ (End.of f)
  have hF : F = Tate.PrimeAdic.rationalMap (Scheme.specAlgebraicClosure k) ℓ f :=
    rationalTateIntegralEndAction_apply ℓ (End.of f)
  rw [← hF, ← LinearMap.det_toMatrix b F]
  exact (degreeData_tate hg hℓ b).det_eq (End.of f)

private theorem map_degreeLine_eq_charpoly {g : ℕ} (hg : A.HasRelativeDimension g)
    (f : End A) (P : Polynomial ℚ)
    (hP : ∀ n : ℕ, endomorphismEulerDegree A g (n • 𝟙 A + (-f).asHom) = P.eval (n : ℚ))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    letI := rationalTateAtClosure_finite hg hℓ
    P.map (algebraMap ℚ ℚ_[ℓ]) =
      (Tate.PrimeAdic.rationalMap (Scheme.specAlgebraicClosure k) ℓ f.asHom).charpoly := by
  have : Module.Finite ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure k) ℓ) :=
    rationalTateAtClosure_finite hg hℓ
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective
    (Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℚ_[ℓ]))).mono ?_
  rintro _ ⟨n, rfl⟩
  let F := Tate.PrimeAdic.rationalMap (Scheme.specAlgebraicClosure k) ℓ f.asHom
  change (P.map (algebraMap ℚ ℚ_[ℓ])).eval (n : ℚ_[ℓ]) = F.charpoly.eval (n : ℚ_[ℓ])
  calc
    _ = algebraMap ℚ ℚ_[ℓ] (P.eval (n : ℚ)) := by
      simpa only [map_natCast] using
        (Polynomial.eval_map_apply (p := P) (algebraMap ℚ ℚ_[ℓ]) (n : ℚ))
    _ = (endomorphismEulerDegree A g (n • 𝟙 A + (-f).asHom) : ℚ_[ℓ]) := by
      rw [hP n]
      rfl
    _ = LinearMap.det (rationalTateIntegralEndAction ℓ (n • 1 + -f)) := by
      rw [rationalTateIntegralEndAction_apply]
      exact endomorphismEulerDegree_eq_tateDet hg hℓ _
    _ = _ := by
      change LinearMap.det _ =
        (Tate.PrimeAdic.rationalMap (Scheme.specAlgebraicClosure k) ℓ f.asHom).charpoly.eval _
      rw [LinearMap.eval_charpoly, ← rationalTateIntegralEndAction_apply, map_add,
        map_nsmul, map_one, map_neg]
      congr 1

/-- The degree polynomial of `n • 𝟙 A - f` gives the characteristic polynomial of `f` on the
rational Tate module at every prime invertible in the base field. -/
theorem exists_rationalEndomorphismCharacteristicPolynomial {g : ℕ} (hg : A.HasRelativeDimension g)
    (f : End A) :
    ∃ P : Polynomial ℚ,
      (∀ n : ℕ, endomorphismEulerDegree A g (n • 𝟙 A + (-f).asHom) = P.eval (n : ℚ)) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0),
        letI := rationalTateAtClosure_finite hg hℓ
        P.map (algebraMap ℚ ℚ_[ℓ]) =
          (Tate.PrimeAdic.rationalMap (Scheme.specAlgebraicClosure k) ℓ f.asHom).charpoly := by
  obtain ⟨P, -, hP⟩ := exists_endomorphismEulerDegree_line hg (𝟙 A) (-f).asHom
  exact ⟨P, hP, fun ℓ _ hℓ => map_degreeLine_eq_charpoly hg f P hP ℓ hℓ⟩

private theorem isIntegral_charpoly_coeff {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (F : Module.End K V) (hF : IsIntegral ℤ F) (i : ℕ) :
    IsIntegral ℤ (F.charpoly.coeff i) := by
  let L := AlgebraicClosure K
  let G := F.baseChange L
  have hG : IsIntegral ℤ G :=
    hF.map ((Module.End.baseChangeHom K L V).restrictScalars ℤ)
  apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ K L) (algebraMap K L).injective).mp
  change IsIntegral ℤ (algebraMap K L (F.charpoly.coeff i))
  rw [← Polynomial.coeff_map, ← LinearMap.charpoly_baseChange]
  refine Polynomial.isIntegral_coeff_of_factors G.charpoly ?_ (IsAlgClosed.splits _) ?_ i
  · rw [G.charpoly_monic.leadingCoeff]
    exact isIntegral_one
  · intro x hx
    obtain ⟨q, hq, hqG⟩ := hG
    refine ⟨q, hq, ?_⟩
    change Polynomial.aeval G q = 0 at hqG
    change Polynomial.aeval x q = 0
    have hroot := Module.End.isRoot_of_hasEigenvalue
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly G x).2 hx)
    have hdiv : minpoly L G ∣ q.map (algebraMap ℤ L) :=
      minpoly.dvd L G (by simpa only [Polynomial.aeval_map_algebraMap] using hqG)
    have hzero := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (x := x) hdiv
      (by simpa [Polynomial.IsRoot] using hroot)
    simpa only [Polynomial.aeval_map_algebraMap] using hzero

private theorem exists_invertible_prime (k : Type u) [Field k] :
    ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : k) ≠ 0 := by
  by_cases h₂ : (2 : k) = 0
  · refine ⟨3, Nat.prime_three, ?_⟩
    rw [show ((3 : ℕ) : k) = (2 : k) + 1 by norm_num, h₂, zero_add]
    exact one_ne_zero
  · exact ⟨2, Nat.prime_two, by simpa using h₂⟩

/-- The Euler degree vanishes on endomorphisms which are not isogenies. -/
theorem endomorphismEulerDegree_eq_zero_of_not_isogeny {g : ℕ} (hg : A.HasRelativeDimension g)
    (f : A ⟶ A) (hf : ¬ IsIsogeny f) :
    endomorphismEulerDegree A g f = 0 := by
  obtain ⟨ℓ, hℓprime, hℓ⟩ := exists_invertible_prime k
  have : Fact ℓ.Prime := ⟨hℓprime⟩
  apply (algebraMap ℚ ℚ_[ℓ]).injective
  rw [map_zero]
  change (endomorphismEulerDegree A g f : ℚ_[ℓ]) = 0
  rw [endomorphismEulerDegree_eq_tateDet hg hℓ]
  exact det_eq_zero_of_not_isogeny ℓ (Scheme.specAlgebraicClosure k).hom
    (natCast_ne_zero_closure hℓ) f hf

/-- For a finite integral endomorphism module, the common Tate characteristic polynomial is
monic over `ℤ`, of degree twice the dimension, and evaluates to the Euler degree on the
endomorphisms `n • 𝟙 A - f`. -/
theorem exists_integralEndomorphismCharacteristicPolynomial [Module.Finite ℤ (End A)]
    {g : ℕ} (hg : A.HasRelativeDimension g) (f : End A) :
    ∃ P : Polynomial ℤ, P.Monic ∧ P.natDegree = 2 * g ∧
      (∀ n : ℕ, endomorphismEulerDegree A g (n • 𝟙 A + (-f).asHom) =
        algebraMap ℤ ℚ (P.eval (n : ℤ))) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0),
        letI := rationalTateAtClosure_finite hg hℓ
        P.map (algebraMap ℤ ℚ_[ℓ]) =
          (Tate.PrimeAdic.rationalMap (Scheme.specAlgebraicClosure k) ℓ f.asHom).charpoly := by
  obtain ⟨Q, hQ, hQchar⟩ := exists_rationalEndomorphismCharacteristicPolynomial hg f
  obtain ⟨ℓ, hℓprime, hℓ⟩ := exists_invertible_prime k
  have : Fact ℓ.Prime := ⟨hℓprime⟩
  have : Module.Finite ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure k) ℓ) :=
    rationalTateAtClosure_finite hg hℓ
  let F := rationalTateIntegralEndAction ℓ f
  have hchar : Q.map (algebraMap ℚ ℚ_[ℓ]) = F.charpoly := by
    rw [show F = _ from rationalTateIntegralEndAction_apply ℓ f]
    exact hQchar ℓ hℓ
  let ρ : End A →ₐ[ℤ] Module.End ℚ_[ℓ]
      (Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure k) ℓ) :=
    { toRingHom := rationalTateIntegralEndAction ℓ
      commutes' := fun n => by
        simp only [Algebra.algebraMap_eq_smul_one, Int.smul_one_eq_cast]
        change rationalTateIntegralEndAction ℓ (n : End A) = _
        exact map_intCast (rationalTateIntegralEndAction ℓ) n }
  have hF : IsIntegral ℤ F := (IsIntegral.of_finite ℤ f).map ρ
  have hintegral (i : ℕ) : IsIntegral ℤ (Q.coeff i) := by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℚ_[ℓ])
      (algebraMap ℚ ℚ_[ℓ]).injective).mp
    change IsIntegral ℤ (algebraMap ℚ ℚ_[ℓ] (Q.coeff i))
    rw [← Polynomial.coeff_map, hchar]
    exact isIntegral_charpoly_coeff F hF i
  obtain ⟨P, hP⟩ := (Polynomial.mem_map_range (algebraMap ℤ ℚ)).2
    (fun i => IsIntegrallyClosed.algebraMap_eq_of_integral (hintegral i))
  change P.map (algebraMap ℤ ℚ) = Q at hP
  have hmap (p : ℕ) [Fact p.Prime] :
      P.map (algebraMap ℤ ℚ_[p]) = Q.map (algebraMap ℚ ℚ_[p]) := by
    rw [← hP, Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℚ_[p]]
  have hinj : Function.Injective (algebraMap ℤ ℚ_[ℓ]) := Int.cast_injective
  refine ⟨P, ?_, ?_, ?_, fun p _ hp => (hmap p).trans (hQchar p hp)⟩
  · apply hinj.monic_map_iff.mpr
    rw [hmap, hchar]
    exact F.charpoly_monic
  · rw [← Polynomial.natDegree_map_eq_of_injective hinj, hmap, hchar, LinearMap.charpoly_natDegree]
    exact (rationalTateAtClosure_rank hg hℓ).2
  · intro n
    rw [hQ, ← hP]
    simpa only [map_natCast] using
      Polynomial.eval_map_apply (p := P) (algebraMap ℤ ℚ) (n : ℤ)

end Langlands.AbelianScheme

#print axioms Langlands.AbelianScheme.rationalTateIntegralEndAction_apply
#print axioms Langlands.AbelianScheme.natCast_ne_zero_closure
#print axioms Langlands.AbelianScheme.rationalTateAtClosure_rank
#print axioms Langlands.AbelianScheme.rationalTateAtClosure_finite
#print axioms Langlands.AbelianScheme.degreeData_tate
#print axioms Langlands.AbelianScheme.endomorphismEulerDegree_eq_tateDet
#print axioms Langlands.AbelianScheme.map_degreeLine_eq_charpoly
#print axioms Langlands.AbelianScheme.exists_rationalEndomorphismCharacteristicPolynomial
#print axioms Langlands.AbelianScheme.isIntegral_charpoly_coeff
#print axioms Langlands.AbelianScheme.exists_invertible_prime
#print axioms Langlands.AbelianScheme.endomorphismEulerDegree_eq_zero_of_not_isogeny
#print axioms Langlands.AbelianScheme.exists_integralEndomorphismCharacteristicPolynomial
