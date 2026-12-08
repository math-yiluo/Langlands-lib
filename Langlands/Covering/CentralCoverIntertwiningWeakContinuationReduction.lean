import Langlands.Covering.CentralCoverConstantTermEvaluation
import Langlands.Covering.CentralCoverIntertwiningContinuationReduction
import Langlands.Global.AdelicIntertwiningWeakContinuationReduction
import Langlands.Global.AdelicTwistedConvolution

/-! # Weak continuation of covering intertwining operators

The difference-polynomial argument of Bernstein–Lapid §8.5 recovers the intertwining
operator from the constant term of the Eisenstein series. Continuous evaluation of
covering constant terms carries the local meromorphic data to the recovered operator. -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Polynomial Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Analysis.Meromorphic
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)

/-- In the regular region, a fixed polynomial in translation by a point of the covering
annihilates the intertwining operator. A polynomial with entire roots annihilates the
remainder of the twisted Eisenstein constant term, and at some parameter these roots
avoid those of the fixed polynomial. -/
def CoverIntertwiningConstantTermDifferenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q) (l' : M' ⟶ Q)
    [IsClosedImmersion (iV ≫ q).hom.hom.left] (π' : Q ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    IsParabolicSubgroup q → LeviSubgroup.IsGeometricUnipotentRadical iV →
    IsRationalLeviSubgroup l' → IsIso (subgroupMultiplication l' iV) → l' ≫ π' = 𝟙 M' →
    IsWeylConjugation p l q l' w c →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU →
      IsUnipotentLift π σ (parabolicUnipotentImage F q iV) jV →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (hK' : IsIwasawaCompact q K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : E → ℂ),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
      IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
        (K.comap (ofInfinite F G).toMonoidHom) rho φ →
      ∃ (t : E) (f : ℂ[X]) (k : ℕ) (root : Fin k → ComplexCharacterParameter F P → ℂ),
        (∀ (j : Fin k) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P),
          Differentiable ℂ (root j ∘ e)) ∧
        (∃ lam₀ : ComplexCharacterParameter F P, ∀ j, f.eval (root j lam₀) ≠ 0) ∧
        ∃ R₀ : ℝ, ∀ lam : ComplexCharacterParameter F P, r.IsRegularParameter hA hT R₀ lam →
          IsCoverTranslationPolynomialSolution t f
            (intertwiningOperator hK hK' π σ iU l iV jV c π' w φ lam) ∧
          IsCoverTranslationPolynomialSolution t (∏ j, (X - C (root j lam)))
            (fun x => hK'.heightPower (-weylParameter l c π' lam) (π x) *
                  coverSubgroupConstantTerm (iV ≫ q)
                    (jV.comp (Subgroup.inclusion
                      (adelicPoints_range_le_parabolicUnipotentImage F q iV)))
                    (eisensteinSeries hK π σ φ lam) x -
                intertwiningOperator hK hK' π σ iU l iV jV c π' w φ lam x)

private theorem isCoverTranslationPolynomialSolution_iff {E : Type v} [Group E]
    (t : E) (p : ℂ[X]) (ψ : E → ℂ) :
    IsCoverTranslationPolynomialSolution t p ψ ↔ aeval (leftTranslationEnd t) p ψ = 0 := by
  refine ⟨fun h => funext fun x => ?_, fun h x => ?_⟩
  · rw [aeval_leftTranslationEnd_apply t p (Nat.lt_succ_self _), h x, Pi.zero_apply]
  · rw [← aeval_leftTranslationEnd_apply t p (Nat.lt_succ_self _), h, Pi.zero_apply]

/-- Fréchet continuation of Eisenstein series and the difference-polynomial identity
imply pointwise meromorphic continuation of the covering intertwining operator. -/
def CoverIntertwiningWeakContinuationReductionStatement : Prop :=
  CoverEisensteinMeromorphicContinuationStatement.{u, v} →
    CoverIntertwiningConstantTermDifferenceStatement.{u, v} →
      CoverIntertwiningWeakMeromorphicContinuationStatement.{u, v}

theorem coverIntertwiningWeakMeromorphicContinuation_of_difference :
    CoverIntertwiningWeakContinuationReductionStatement.{u, v} := by
  intro hE hD F _ _ G P M U Q M' V A _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ π' w c
    hG hU hQ hV hl' hiso hproj hW E _ _ _ π σ jU jV hπ hσ hjU hjV
    K hK hK' N d rho hsmooth hcalc φ hmax hrho hφ
  classical
  have : FiniteDimensional ℂ (ComplexCharacterParameter F P) := by
    have := (r.rationalCharacters_free_finite hG).2
    exact Module.Finite.base_change ℤ ℂ _
  have : Module.Free ℂ (ComplexCharacterParameter F P) :=
    Module.Free.of_divisionRing (K := ℂ) (V := ComplexCharacterParameter F P)
  let op : ComplexCharacterParameter F P → E → ℂ :=
    intertwiningOperator hK hK' π σ iU l iV jV c π' w φ
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0
    have := subsingleton_adelicGroupPoints_of_rank_zero' rho hrho
    have hconst : op = fun _ => op 0 := by
      funext lam x
      simp only [op, intertwiningOperator, intertwiningIntegral, intertwiningIntegrand,
        parameterTwist, IsIwasawaCompact.heightPower_eq_one_of_subsingleton]
    refine ⟨op, univ, ?_, 0, fun lam _ => rfl⟩
    rw [hconst]
    exact isMeromorphicInCoordinatesOn_const _
  · obtain ⟨E', ⟨R₁, hR₁⟩, hloc⟩ :=
      hE F G P M U A p iU l a r hA hT hG hU E π σ jU hπ hσ hjU K hK rho hN hrho
        hsmooth hcalc φ hmax hφ
    obtain ⟨t, f, k, root, hroot, ⟨lam₀, hlam₀⟩, R₂, hR₂⟩ :=
      hD F G P M U Q M' V A p iU l a r hA hT q iV l' π' w c hG hU hQ hV hl' hiso hproj hW
        E π σ jU jV hπ hσ hjU hjV K hK hK' rho hsmooth hcalc φ hmax hrho hφ
    have : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G
        (SubgroupFunctor.range (iV ≫ q))) :=
      AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F (iV ≫ q)
        hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent
    let incl := Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV)
    let lift := jV.comp incl
    have hlift : IsUnipotentLift π σ _ lift := by
      refine ⟨hjV.continuous.comp ?_, fun x => hjV.lift (incl x),
        fun x hx => hjV.rational (incl x) hx⟩
      exact continuous_subtype_val.subtype_mk _
    let m := Module.finrank ℂ (ComplexCharacterParameter F P)
    let e₀ : (Fin m → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P :=
      (Module.finBasis ℂ (ComplexCharacterParameter F P)).equivFun.symm
    let height : (Fin m → ℂ) → E → ℂ :=
      fun s y => hK'.heightPower (-weylParameter l c π' (e₀ s)) (π y)
    let Φ : (Fin m → ℂ) → E → ℂ :=
      fun s y => height s y * coverSubgroupConstantTerm (iV ≫ q) lift (E' (e₀ s)) y
    let Wp : (Fin m → ℂ) → ℂ[X] := fun s => ∏ j, (C (f.eval (root j (e₀ s))) - f)
    let den : (Fin m → ℂ) → ℂ := fun s => ∏ j, f.eval (root j (e₀ s))
    let B : ℕ := k * f.natDegree + 1
    have hWdeg (s : Fin m → ℂ) : (Wp s).natDegree < B := by
      refine lt_of_le_of_lt ?_ (Nat.lt_succ_self _)
      refine (natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => (natDegree_sub_le _ _).trans
        (by rw [natDegree_C, Nat.zero_max])).trans ?_
      simp
    let Ψ : E → (Fin m → ℂ) → ℂ :=
      fun x s => (den s)⁻¹ * aeval (leftTranslationEnd t) (Wp s) (Φ s) x
    have hrootd (j : Fin k) : Differentiable ℂ fun s => root j (e₀ s) := hroot j m e₀
    have hdend : Differentiable ℂ den := by
      have h := (entireSubalgebra m).prod_mem (t := Finset.univ)
        (f := fun j => fun s => f.eval (root j (e₀ s)))
        fun j _ => f.differentiable.comp (hrootd j)
      have he : (∏ j ∈ Finset.univ, fun s => f.eval (root j (e₀ s))) = den := by
        funext s
        simp only [den, Finset.prod_apply]
      rw [he] at h
      exact h
    have hden₀ : den (e₀.symm lam₀) ≠ 0 := by
      simp only [den, LinearEquiv.apply_symm_apply]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => hlam₀ j
    have hheight (y : E) : Differentiable ℂ fun s => height s y :=
      hK'.differentiable_heightPower ((-weylParameter l c π').comp e₀.toLinearMap) (π y)
    have hcoefd (n : ℕ) : Differentiable ℂ fun s => (Wp s).coeff n :=
      differentiable_coeff_recoveryPolynomial f hrootd n
    have hCT (s₀ : Fin m → ℂ) : HasLocalMeromorphicData
        (fun y s => coverSubgroupConstantTerm (iV ≫ q) lift (E' (e₀ s)) y) s₀ := by
      obtain ⟨W, hs₀, R, L, -, floc, D, hf, hfD⟩ := hloc m e₀ s₀
      refine hasLocalMeromorphicData_of_isMeromorphicOn hf
        (fun y => UniformGrowthFrechetSpace.constantTermEvaluation (iV ≫ q) hsmooth hcalc
          rho hN hrho R L hπ.isCoveringMap hlift y) (fun s hs y => ?_) hs₀
      rw [UniformGrowthFrechetSpace.constantTermEvaluation_apply, (hfD s hs).1]
    have hΨloc (s₀ : Fin m → ℂ) : HasLocalMeromorphicData Ψ s₀ := by
      refine (hCT s₀).combination hdend hden₀ B
        (fun x n s => (Wp s).coeff n * height s (t ^ n * x))
        (fun x n => (hcoefd n).mul (hheight _)) (fun x n => t ^ n * x) fun x s => ?_
      simp only [Ψ, aeval_leftTranslationEnd_apply t (Wp s) (hWdeg s)]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [Φ, mul_assoc]
    obtain ⟨D, hD⟩ := exists_isMeromorphicOn_pi_of_local hΨloc
    let R₀ := max R₁ R₂
    let family : ComplexCharacterParameter F P → E → ℂ := fun lam =>
      if r.IsRegularParameter hA hT R₀ lam then op lam else fun x => Ψ x (e₀.symm lam)
    let Z : Set (Fin m → ℂ) := {s | den s ≠ 0}
    have hZo : IsOpen Z := isOpen_ne_fun hdend.continuous continuous_const
    have hZd : Dense Z := by
      refine dense_iff_inter_open.mpr fun O hO hOne => ?_
      obtain ⟨s, hsO, hs⟩ := exists_ne_zero_of_differentiable hdend hden₀ hO hOne
      exact ⟨s, hsO, hs⟩
    refine ⟨family, e₀ '' (D ∩ Z), ?_, R₀,
      fun lam hlam => by simp only [family, hlam, ↓reduceIte, op]⟩
    apply isMeromorphicInCoordinatesOn_of_coordinates e₀
    rw [e₀.injective.preimage_image]
    refine hD.congr_mono (hD.1.inter hZo) (hD.2.1.inter_of_isOpen_left hZd hD.1)
      inter_subset_left fun s hs => ?_
    funext x
    simp only [Function.comp_apply, family]
    split_ifs with hreg
    · have hreg₁ : r.IsRegularParameter hA hT R₁ (e₀ s) :=
        fun α hα => lt_of_le_of_lt (le_max_left _ _) (hreg α hα)
      have hreg₂ : r.IsRegularParameter hA hT R₂ (e₀ s) :=
        fun α hα => lt_of_le_of_lt (le_max_right _ _) (hreg α hα)
      obtain ⟨hf₀, hg₀⟩ := hR₂ (e₀ s) hreg₂
      rw [isCoverTranslationPolynomialSolution_iff] at hf₀ hg₀
      have hΦs : Φ s = fun y => height s y *
          coverSubgroupConstantTerm (iV ≫ q) lift (eisensteinSeries hK π σ φ (e₀ s)) y := by
        simp only [Φ, hR₁ (e₀ s) hreg₁]
      have hrec := aeval_recoveryPolynomial t f (fun j => root j (e₀ s)) (ψ := op (e₀ s))
        (Φ := Φ s) hf₀ (by rw [hΦs]; exact hg₀)
      have hds : den s ≠ 0 := hs.2
      simp only [Ψ, Wp, hrec, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hds, one_mul]
    · simp only [LinearEquiv.symm_apply_apply]

end Langlands.Covering.CentralCover
