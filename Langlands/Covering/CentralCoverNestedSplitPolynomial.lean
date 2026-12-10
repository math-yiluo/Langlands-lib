import Langlands.Covering.CentralCoverComponentEquations
import Langlands.Covering.CentralCoverNestedSplitSections
import Langlands.Covering.CentralCoverParabolicSplitExponents

/-! # Split polynomials and nested constant terms on a finite central covering -/

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Multiplicative
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints

universe u v

section Degree

variable {F : Type u} [Field F] {P : GroupScheme (Spec (CommRingCat.of F))}
  {E : Type v} [Group E]
  {s : Multiplicative (RealCharacterDual F P) →* E}
  {lam : ComplexCharacterParameter F P} {k : ℕ} {f : E → ℂ}

/-- A polynomial of a lifted split translation preserves the exponent and its degree bound. -/
theorem HasCoverSplitExponentOfDegree.aeval (hf : HasCoverSplitExponentOfDegree s lam k f)
    (a : Multiplicative (RealCharacterDual F P)) (p : ℂ[X]) :
    HasCoverSplitExponentOfDegree s lam k (Polynomial.aeval (leftTranslationEnd (s a)) p f) := by
  intro e
  let B := p.natDegree + 1
  have hB : p.natDegree < B := Nat.lt_succ_self _
  have heq :
      (fun ℓ : RealCharacterDual F P =>
        Polynomial.aeval (leftTranslationEnd (s a)) p f (s (ofAdd ℓ) * e) *
          Complex.exp (-complexParameterPairing F P lam ℓ)) =
      ∑ n ∈ Finset.range B, p.coeff n • (fun ℓ : RealCharacterDual F P =>
        f (s (ofAdd ℓ) * ((s a) ^ n * e)) * Complex.exp (-complexParameterPairing F P lam ℓ)) := by
    funext ℓ
    rw [aeval_leftTranslationEnd_apply _ _ hB, Finset.sum_mul, Finset.sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hc : Commute ((s a) ^ n) (s (ofAdd ℓ)) :=
      ((Commute.all a (ofAdd ℓ)).map s).pow_left n
    rw [← mul_assoc, hc.eq, mul_assoc]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [heq]
  exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (hf ((s a) ^ n * e))

end Degree

namespace CoverStandardRadicalLifts

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {E : Type v} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* AdelicGroupPoints F G}
  {σ : rationalSubgroup F G →* E} (j : CoverStandardRadicalLifts fam π σ)
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {Q R : StandardIndex F G fam.i fam.ν} (sR : CoverPositiveSplitSection fam π R)
  (a : Multiplicative (RealCharacterDual F (fam.P R))) (p : ℂ[X]) (f : E → ℂ)

local notation "Λ" => MonoidHom.range (parabolicRationalLift σ (Standard.parabolicHom fam.i fam.ν ∅))

/-- Taking the smaller constant term commutes with a polynomial in a split shift
applied to the larger constant term, with the same shift acting at both indices. -/
def CoverNestedSplitPolynomialStatement : Prop :=
  have := hπ
  have := hσ
  have := ‹IsTopologicalGroup E›
  Q ≤ R → Continuous f → IsLeftInvariantUnder Λ f →
    j.constantTerm Q (aeval (leftTranslationEnd (sR.lift a)) p (j.constantTerm R f)) =
      aeval (leftTranslationEnd (sR.lift a)) p (j.constantTerm Q f)

theorem coverNestedSplitPolynomial : j.CoverNestedSplitPolynomialStatement hπ hσ (Q := Q) sR a p f := by
  intro hQR hf hΛ
  let B := p.natDegree + 1
  have hB : p.natDegree < B := Nat.lt_succ_self _
  let S := Set.range sR.lift
  let V := Submodule.span ℂ ((fun b x => j.constantTerm R f (b * x)) '' S)
  have hNorm (b : E) (hb : b ∈ S) : IsLiftedLeviNormalizingPoint (π := π) R b := by
    obtain ⟨d, rfl⟩ := hb
    exact coverPositiveSplit_isLiftedLeviNormalizingPoint fam R hπ (sR.lift_mem d)
  obtain ⟨T, hT, hGen⟩ := j.coverNestedSplitConstantTerm hπ hσ (Q := Q) (P := R) S f hQR hf hΛ hNorm
  have hpow (n : ℕ) : sR.lift a ^ n ∈ S := ⟨a ^ n, sR.lift.map_pow a n⟩
  let w (n : ℕ) : V := ⟨_, Submodule.subset_span ⟨sR.lift a ^ n, hpow n, rfl⟩⟩
  let g : V := ∑ n ∈ Finset.range B, p.coeff n • w n
  have hg : g.val = aeval (leftTranslationEnd (sR.lift a)) p (j.constantTerm R f) := by
    funext x
    rw [aeval_leftTranslationEnd_apply _ _ hB]
    dsimp only [g]
    rw [Submodule.coe_sum, Finset.sum_apply]
    rfl
  rw [← hg, ← hT g]
  funext x
  rw [aeval_leftTranslationEnd_apply _ _ hB]
  dsimp only [g]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact congrArg (fun y : ℂ => p.coeff n * y) (congrFun (hGen _ (hpow n)) x)

end CoverStandardRadicalLifts

end Langlands.Covering.CentralCover
