import Langlands.Global.AdelicSquareIntegrableEisensteinStandardization
import Langlands.Global.AdelicSquareIntegrableStandardRegularLabels
import Langlands.Global.AdelicCharacterParameterPullback
import Langlands.Global.AdelicWavePacketRationalInvariance

/-! # Regular exponent labels for arbitrary inducing data in one standard family -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

section Labels

variable {F : Type} [Field F] [NumberField F] {G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Affine exponent labels of bounded count and degree for one target and a specified
series. The subunitarity condition is tested on the actual positive split points. -/
def StandardParabolicFamily.HasRegularAffineLabels (fam : StandardParabolicFamily F G)
    (J : StandardIndex F G fam.i fam.ν) (b n : ℕ)
    (regular : ℝ → ComplexCharacterParameter F P → Prop)
    (E : ComplexCharacterParameter F P → AdelicGroupPoints F G → ℂ) : Prop :=
  ∃ (R : ℝ) (k : ℕ)
    (L : Fin k → ComplexCharacterParameter F P →ₗ[ℂ] ComplexCharacterParameter F (fam.P J))
    (c : Fin k → ComplexCharacterParameter F (fam.P J)),
    k ≤ b ∧
    (∀ (j : Fin k) (x : RealCharacterParameter F P)
      (s : PositiveRealTorus.intrinsicSubgroup F (fam.A J)), fam.IsDominantSplitPoint J s →
        let a := PositiveRealTorus.positivePointMap F (fam.P J) (fam.A J) (fam.a J ≫ fam.l J) s
        ‖parameterPower F (fam.P J) (L j (imaginaryParameter F P x) + c j) a‖ ≤
          ‖fam.halfModulus J a‖) ∧
    ∀ lam, regular R lam → ∃ f : Fin k → AdelicGroupPoints F G → ℂ,
      (∀ j, fam.HasPolynomialOrbit J (L j lam + c j) n (f j)) ∧
      fam.constantTerm J (E lam) = ∑ j, f j

end Labels

private theorem restrict_imaginary {F : Type} [Field F] [NumberField F]
    {P Q : GroupScheme (Spec (CommRingCat.of F))} (p : Q ⟶ P) (x : RealCharacterParameter F P) :
    parameterRestrict p (imaginaryParameter F P x) =
      imaginaryParameter F Q (realCharacterParameterPullback p x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s χ => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The inducing sign and exponent decomposition give regular exponent labels for an
arbitrary source at all targets in one standard family, with common bounds. -/
def EisensteinRegularLabelsOneFamilyStatement : Prop :=
  AutomorphicExponentDecompositionStatement.{0} →
  SquareIntegrableInducedExponentSignsStatement →
  ∀ (F : Type) [Field F] [NumberField F]
    (G P M U : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    haveI : LocallyOfFiniteType P.X.hom :=
      IsClosedSubgroup.locallyOfFiniteType (j := p) ‹IsClosedImmersion p.hom.hom.left›
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : AdelicGroupPoints F G → ℂ),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
      IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p iU l φ →
      ∃ (fam : StandardParabolicFamily F G) (b n : ℕ) (R₀ : ℝ),
        (∀ lam, r.IsRegularParameter hA hT R₀ lam → Continuous (hK.eisensteinSeries φ lam)) ∧
        ∀ J : StandardIndex F G fam.i fam.ν,
          fam.HasRegularAffineLabels J b n (r.IsRegularParameter hA hT) (hK.eisensteinSeries φ)

set_option maxHeartbeats 4500000 in
theorem eisensteinRegularLabelsOneFamily : EisensteinRegularLabelsOneFamilyStatement := by
  classical
  intro hDecomp hSign F _ _ G P M U A _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT hG hU K hK N d rho
    hsmooth hcalc φ hKmax hrho hφ
  obtain ⟨fam, I, L, h₀, t, e, m, v, ell, hLmax, hLlevi, hv, instW, instF, hReg, B, hComparison⟩ :=
    squareIntegrableEisensteinStandardization F G P M U A p iU l a r hA hT hG hU K hK
      rho hsmooth hcalc φ hKmax hrho hφ
  let : Fintype (relativeWeylGroup fam.i) := instW
  let : ∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left := instF
  let hL := fam.isIwasawaCompact_of_minimal h₀ I
  let z := ofInfinite F G t
  let E (i : Fin m) (lam : ComplexCharacterParameter F P) :=
    hL.eisensteinSeries (v i) (parameterRestrict e.hom lam)
  let weight (i : Fin m) (lam : ComplexCharacterParameter F P) := Complex.exp (ell i lam)
  let rightSeries (i : Fin m) (lam : ComplexCharacterParameter F P) (g : AdelicGroupPoints F G) :=
    E i lam (g * z⁻¹)
  have hSeries {lam} (h : r.IsRegularParameter hA hT B lam) :
      hK.eisensteinSeries φ lam = fun g => ∑ i, weight i lam * rightSeries i lam g := by
    funext g
    have hEq := (hComparison lam h).2 (g * z⁻¹)
    change hK.eisensteinSeries φ lam ((g * z⁻¹) * z) =
      ∑ i, weight i lam * rightSeries i lam g at hEq
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hEq
  have hContinuous {lam} (h : r.IsRegularParameter hA hT B lam) (i : Fin m) :
      Continuous (rightSeries i lam) :=
    ((hComparison lam h).1 i).comp (continuous_id.mul_const z⁻¹)
  have hInvariant (lam) (i : Fin m) :
      IsLeftInvariantUnder F G (rationalSubgroup F G) (rightSeries i lam) := by
    intro x hx g
    have hinv := eisensteinSeries_leftRationalInvariant hL (hv i).1.1 (fam.isUnipotentRadical I)
      (fam.isCompatible I).levi (parameterRestrict e.hom lam)
    change E i lam ((x * g) * z⁻¹) = E i lam (g * z⁻¹)
    rw [mul_assoc]
    exact hinv x hx _
  have hLabels (i : Fin m) :=
    fam.squareIntegrableStandardRegularLabelsReduction hDecomp hSign L h₀ hLmax hLlevi
      rho hsmooth hrho I (v i) (hv i)
  choose b d hLabels using hLabels
  let degree := Finset.univ.sup d
  refine ⟨fam, ∑ i, b i, degree, B, fun lam hlam => ?_, fun J => ?_⟩
  · rw [hSeries hlam]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (hContinuous hlam i)
  · choose R k A c hk hLabel using fun i => hLabels i J
    let total := ∑ i, k i
    let index : ((i : Fin m) × Fin (k i)) ≃ Fin total := finSigmaFinEquiv
    let slope (j : Fin total) := (A (index.symm j).1 (index.symm j).2).comp (parameterRestrict e.hom)
    let offset (j : Fin total) := c (index.symm j).1 (index.symm j).2
    let threshold := max B (∑ i, max (R i) 0)
    have hth (i : Fin m) : R i ≤ threshold :=
      (le_max_left _ _).trans ((Finset.single_le_sum (f := fun j => max (R j) 0)
        (fun j _ => le_max_right _ _) (Finset.mem_univ i)).trans (le_max_right _ _))
    refine ⟨threshold, total, slope, offset, Finset.sum_le_sum (fun i _ => hk i), ?_, ?_⟩
    · intro j x s hs
      simpa only [slope, offset, LinearMap.comp_apply, restrict_imaginary] using
        (hLabel (index.symm j).1).1 (index.symm j).2 (realCharacterParameterPullback e.hom x) s hs
    · intro lam hlam
      have hlamB : r.IsRegularParameter hA hT B lam := fun α hα =>
        (le_max_left _ _).trans_lt (hlam α hα)
      have hExp (i : Fin m) := (hLabel i).2 (parameterRestrict e.hom lam)
        (hReg (R i) lam (fun α hα => (hth i).trans_lt (hlam α hα)))
      choose f hf hEq using hExp
      let part (j : (i : Fin m) × Fin (k i)) (g : AdelicGroupPoints F G) :=
        weight j.1 lam * f j.1 j.2 (g * z⁻¹)
      refine ⟨part ∘ index.symm, ?_, ?_⟩
      · intro j
        let a := index.symm j
        have hPoly := fam.hasPolynomialOrbit_of_degree_le J
          (Finset.le_sup (f := d) (Finset.mem_univ a.1)) (hf a.1 a.2)
        have hRight : fam.HasPolynomialOrbit J (A a.1 a.2 (parameterRestrict e.hom lam) + c a.1 a.2)
            degree (fun g => f a.1 a.2 (g * z⁻¹)) := by
          intro g
          obtain ⟨q, hq, heval⟩ := hPoly (g * z⁻¹)
          refine ⟨q, hq, fun x hx => ?_⟩
          simpa only [StandardParabolicFamily.unnormalizedAction, mul_assoc] using heval x hx
        exact fam.hasPolynomialOrbit_const_mul J hRight (weight a.1 lam)
      · rw [hSeries hlamB, fam.constantTerm_finset_sum J Finset.univ
          (fun i => weight i lam) (fun i => rightSeries i lam) (fun i _ g =>
            fam.integrable_constantTermIntegrand_of_rationalInvariant J
              (hContinuous hlamB i) (hInvariant lam i) g)]
        funext g
        have hRight (i : Fin m) :
            fam.constantTerm J (rightSeries i lam) g = fam.constantTerm J (E i lam) (g * z⁻¹) := by
          unfold StandardParabolicFamily.constantTerm subgroupConstantTerm
          simp only [rightSeries, mul_assoc]
        rw [Finset.sum_apply]
        calc
          ∑ i, weight i lam * fam.constantTerm J (rightSeries i lam) g =
              ∑ i, ∑ j, part ⟨i, j⟩ g := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hRight i, hEq i, Finset.sum_apply, Finset.mul_sum]
          _ = ∑ j : (i : Fin m) × Fin (k i), part j g :=
            (Fintype.sum_sigma (fun j : (i : Fin m) × Fin (k i) => part j g)).symm
          _ = ∑ j, (part ∘ index.symm) j g :=
            (Equiv.sum_comp index.symm (fun j => part j g)).symm

end Langlands.Global
