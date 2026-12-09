import Langlands.Covering.CentralCoverEisensteinCompactComparison
import Langlands.Covering.CentralCoverEisensteinCompactCutoffs
import Langlands.Covering.CentralCoverEisensteinRationalCosets
import Langlands.Covering.CentralCoverIntertwiningStandardDifference
import Langlands.Global.IntertwiningDifference.CompactChange

/-! # Change of compact in the covering difference-polynomial equation -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)

/-- A finite combination of translation-polynomial solutions is still a solution
after multiplication by a function invariant under the translation. -/
theorem IsCoverTranslationPolynomialSolution.mul_sum {E : Type v} [Group E]
    {I : Type w} (S : Finset I) {b : E} {D : ℂ[X]} {ratio : E → ℂ}
    (hRatio : ∀ e, ratio (b * e) = ratio e) (coef : I → ℂ) {Φ : I → E → ℂ}
    (h : ∀ i ∈ S, IsCoverTranslationPolynomialSolution b D (Φ i)) :
    IsCoverTranslationPolynomialSolution b D (fun e => ratio e * ∑ i ∈ S, coef i * Φ i e) := by
  intro e
  have hpow (k : ℕ) : ratio (b ^ k * e) = ratio e := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, hRatio, ih]
  calc
    ∑ k ∈ Finset.range (D.natDegree + 1), D.coeff k *
        (ratio (b ^ k * e) * ∑ i ∈ S, coef i * Φ i (b ^ k * e)) =
      ratio e * ∑ i ∈ S, coef i * ∑ k ∈ Finset.range (D.natDegree + 1),
        D.coeff k * Φ i (b ^ k * e) := by
      simp_rw [hpow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = 0 := by
      rw [Finset.sum_eq_zero fun i hi => by rw [h i hi e, mul_zero], mul_zero]

/-- The simultaneous difference equations for one maximal compact transport
to a maximal compact with the same infinite projection. -/
def CoverDifferenceCompactChangeStatement : Prop :=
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
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q)
    [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (π' : Q ⟶ M') (n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    LeviSubgroup.IsGeometricUnipotentRadical iV →
    ∀ (K L : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) (hL : IsIwasawaCompact p L)
      (hQK : IsIwasawaCompact q K) (hQL : IsIwasawaCompact q L),
    IsMaximalCompactSubgroup F G K → IsMaximalCompactSubgroup F G L →
    K.map (infinite F G).toMonoidHom = L.map (infinite F G).toMonoidHom →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ → IsUnipotentLift π σ _ jU → IsUnipotentLift π σ _ jV →
    ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : E → ℂ),
    let Γ := parabolicCoverSubgroup σ iU l jU
    IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ (K.comap (ofInfinite F G).toMonoidHom) rho φ →
    (∀ {I : Type u} [Fintype I] (ψ : I → E → ℂ),
      (∀ j, IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ (L.comap (ofInfinite F G).toMonoidHom)
        rho (ψ j)) →
      CoverDifferenceFamilyConclusion r hA hT iU iV π' n c hL hQL π σ jV ψ) →
    CoverDifferenceConclusion r hA hT iU iV π' n c hK hQK π σ jV φ

theorem coverDifference_of_compactChange : CoverDifferenceCompactChangeStatement.{u, v} := by
  classical
  intro F _ _ G P M U Q M' V A _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV _ π' n c hG hU hV
    K L hK hL hQK hQL hmaxK hmaxL hinf E _ _ _ π σ jU jV hπ hσ hjU hjV
    N d rho hsmooth hcalc φ Γ hφ hcore
  obtain ⟨S, cut, hcut, hTwist⟩ := coverEisensteinFiniteCompactCutoffs F G P M U p iU l K L hK hL
    hmaxK hmaxL hinf E π σ jU hπ hσ hjU rho hsmooth hcalc φ hφ
  let ψ : S → E → ℂ := fun z => cut z.val
  have hψ (z : S) : IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ (L.comap (ofInfinite F G).toMonoidHom)
      rho (ψ z) := hcut z.val z.property
  obtain ⟨b, f, k, root, ⟨x, hb⟩, hdiff, hsep, R₁, hR₁⟩ := hcore ψ hψ
  choose R₂ hR₂ using fun z : S => coverEisensteinRegularContinuity F G P M U A p iU l a r hA hT hG hU
    E π σ jU hπ hσ hjU L hL rho (ψ z) (hψ z).2.1.1 (hψ z).1 (hψ z).2.2.2.2
  let R : ℝ := max R₁ (∑ z : S, |R₂ z|)
  refine ⟨b, f, k, root, ⟨x, hb⟩, hdiff, hsep, R, fun lam hlam => ?_⟩
  have hreg₁ : r.IsRegularParameter hA hT R₁ lam :=
    ParabolicRootPresentation.IsRegularParameter.mono r hA hT (le_max_left _ _) hlam
  have hreg₂ (z : S) : r.IsRegularParameter hA hT (R₂ z) lam :=
    ParabolicRootPresentation.IsRegularParameter.mono r hA hT
      ((le_abs_self _).trans ((Finset.single_le_sum (f := fun z => |R₂ z|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ z)).trans (le_max_right _ _))) hlam
  let mu := weylParameter l c π' lam
  let ratio := fun e => hQK.heightPower (-mu) (π e) * hQL.heightPower mu (π e)
  let coef (z : S) := Complex.exp (complexParameterPairing F P lam z.val)
  have hRatio (e : E) : ratio (b * e) = ratio e := by
    simp only [ratio, map_mul, hb]
    exact hQK.heightPower_crossCompact_ratio_map_mul hQL mu x (π e)
  have hTw (e : E) : parameterTwist hK π φ lam e =
      ∑ z : S, coef z * parameterTwist hL π (ψ z) lam e := by
    rw [hTwist lam e, ← Finset.sum_coe_sort S]
  have hcompact := AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F (iV ≫ q)
    hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent
  have hcomp := coverEisensteinCompactComparison F G P M U Q M' V p iU l q iV π' n c K L
    hK hL hQK hQL E π σ jV hjV hcompact S Finset.univ coef φ ψ lam hTw
    (fun z _ e => ((hR₂ z lam (hreg₂ z)).2 e).of_norm)
    (fun z _ e => (hR₁ lam hreg₁ z).1 e)
    (fun z _ => (hR₂ z lam (hreg₂ z)).1)
    (fun z _ => eisensteinSeries_leftRationalInvariant hL hσ hjU (hψ z).1 r.isCompatible.levi hU lam)
  have hop : intertwiningOperator hK hQK π σ iU l iV jV c π' n φ lam = fun e =>
      ratio e * ∑ z : S, coef z * intertwiningOperator hL hQL π σ iU l iV jV c π' n (ψ z) lam e :=
    funext fun e => (hcomp e).1
  let lift := jV.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV))
  have hdiffOp : (fun e => hQK.heightPower (-mu) (π e) *
        coverSubgroupConstantTerm (iV ≫ q) lift (eisensteinSeries hK π σ φ lam) e -
      intertwiningOperator hK hQK π σ iU l iV jV c π' n φ lam e) = fun e =>
      ratio e * ∑ z : S, coef z * (hQL.heightPower (-mu) (π e) *
          coverSubgroupConstantTerm (iV ≫ q) lift (eisensteinSeries hL π σ (ψ z) lam) e -
        intertwiningOperator hL hQL π σ iU l iV jV c π' n (ψ z) lam e) :=
    funext fun e => (hcomp e).2
  constructor
  · rw [hop]
    exact IsCoverTranslationPolynomialSolution.mul_sum Finset.univ hRatio coef
      (fun z _ => (hR₁ lam hreg₁ z).2.1)
  · change IsCoverTranslationPolynomialSolution b _ (fun e => hQK.heightPower (-mu) (π e) *
      coverSubgroupConstantTerm (iV ≫ q) lift (eisensteinSeries hK π σ φ lam) e -
        intertwiningOperator hK hQK π σ iU l iV jV c π' n φ lam e)
    rw [hdiffOp]
    exact IsCoverTranslationPolynomialSolution.mul_sum Finset.univ hRatio coef
      (fun z _ => (hR₁ lam hreg₁ z).2.2)

end Langlands.Covering.CentralCover
