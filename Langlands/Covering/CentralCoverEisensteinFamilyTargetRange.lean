import Langlands.Covering.CentralCoverEisensteinFamilyRegularComparison
import Langlands.Covering.CentralCoverEisensteinCuspidalRows

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme.RealTorusSpace

universe u v w z

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q₁ M₁ V₁ Q₂ M₂ V₂ : GroupScheme (Spec (CommRingCat.of F))}
  {A A₁ A₂ : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q₁.X.left] [IsAffine V₁.X.left] [IsAffine Q₂.X.left] [IsAffine V₂.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {q₁ : Q₁ ⟶ G} [IsClosedImmersion q₁.hom.hom.left] {iV₁ : V₁ ⟶ Q₁} {l₁ : M₁ ⟶ Q₁}
  [IsClosedImmersion (iV₁ ≫ q₁).hom.hom.left] {a₁ : A₁.toGrp ⟶ M₁} (r₁ : ParabolicRootPresentation q₁ l₁ a₁)
  [Mono r₁.data.i.hom.hom.left] [Fintype (relativeWeylGroup r₁.data.i)]
  [Mono (CommGroupScheme.groupHom r₁.data.f).hom.hom.left]
  (hA₁ : IsSplitTorus A₁.toGrp) (hT₁ : IsSplitTorus r₁.data.T.toGrp)
  {q₂ : Q₂ ⟶ G} [IsClosedImmersion q₂.hom.hom.left] {iV₂ : V₂ ⟶ Q₂} {l₂ : M₂ ⟶ Q₂}
  [IsClosedImmersion (iV₂ ≫ q₂).hom.hom.left] {a₂ : A₂.toGrp ⟶ M₂} (r₂ : ParabolicRootPresentation q₂ l₂ a₂)
  [Mono r₂.data.i.hom.hom.left] [Fintype (relativeWeylGroup r₂.data.i)]
  [Mono (CommGroupScheme.groupHom r₂.data.f).hom.hom.left]
  (hA₂ : IsSplitTorus A₂.toGrp) (hT₂ : IsSplitTorus r₂.data.T.toGrp)
  (proj₁ : Q₁ ⟶ M₁) (proj₂ : Q₂ ⟶ M₂)
  (n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c₁ : M₁ ⟶ M) (c₂ : M₂ ⟶ M)
  (f : Q₂ ≅ Q₁)
  {K : Subgroup (AdelicGroupPoints F G)} (hKP : IsIwasawaCompact p K)
  (hK₁ : IsIwasawaCompact q₁ K) (hK₂ : IsIwasawaCompact q₂ K)
  {E : Type v} [Group E] [TopologicalSpace E]
  (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
  (jU : parabolicUnipotentImage F p iU →* E)
  (jV₁ : parabolicUnipotentImage F q₁ iV₁ →* E) (jV₂ : parabolicUnipotentImage F q₂ iV₂ →* E)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- The regular family comparison passes between presentations of the target
parabolic with matching parameters and agreeing represented radical lifts. -/
def CoverEisensteinFamilyTargetRangeStatement : Prop :=
  f.hom ≫ q₁ = q₂ → SubgroupFunctor.range q₁ = SubgroupFunctor.range q₂ →
  SubgroupFunctor.range (iV₁ ≫ q₁) = SubgroupFunctor.range (iV₂ ≫ q₂) →
  (∀ a b, a.val = b.val → coverRepresentedRadicalLift iV₁ jV₁ a = coverRepresentedRadicalLift iV₂ jV₂ b) →
  parabolicCoverSubgroup σ iV₂ l₂ jV₂ ≤ parabolicCoverSubgroup σ iV₁ l₁ jV₁ →
  (∀ R : ℝ, ∃ T : ℝ, ∀ mu, r₂.IsRegularParameter hA₂ hT₂ T (parameterRestrict f.hom mu) →
    r₁.IsRegularParameter hA₁ hT₁ R mu) →
  (∀ lam, weylParameter l c₂ proj₂ lam = parameterRestrict f.hom (weylParameter l c₁ proj₁ lam)) →
  CoverFamilyRegularComparison.{u, v, w, z} iU l r hA hT iV₂ l₂ r₂ hA₂ hT₂ proj₂ n c₂
    hKP hK₂ π σ jU jV₂ rho hsmooth hcalc →
  CoverFamilyRegularComparison.{u, v, w, z} iU l r hA hT iV₁ l₁ r₁ hA₁ hT₁ proj₁ n c₁
    hKP hK₁ π σ jU jV₁ rho hsmooth hcalc

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
set_option maxHeartbeats 6000000 in
theorem coverEisensteinFamilyTargetRange : CoverEisensteinFamilyTargetRangeStatement.{u, v, w, z}
    r hA hT r₁ hA₁ hT₁ r₂ hA₂ hT₂ proj₁ proj₂ n c₁ c₂ f hKP hK₁ hK₂ π σ jU jV₁ jV₂ rho hsmooth hcalc := by
  intro hf hq hV hLift hSub hRegular hW hcmp Ix _ φ b Db hφ hb EP DP hEP hEPreg Jx _ ψ coeff Dc hψ hcoeff hMreg R
  classical
  obtain ⟨T, hTreg⟩ := hRegular R
  have hψ₂ (i : Jx) : IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iV₂ l₂ jV₂)
      (K.comap (ofInfinite F G).toMonoidHom) rho (ψ i) :=
    ⟨fun x hx => (hψ i).1 x (hSub hx), (hψ i).2⟩
  have he (f₀ : E → ℂ) (mu : ComplexCharacterParameter F Q₁) (g : E) :
      eisensteinSeries hK₁ π σ f₀ mu g = eisensteinSeries hK₂ π σ f₀ (parameterRestrict f.hom mu) g :=
    congrFun (coverEisensteinSeries_restrict_range (π := π) (σ := σ) hK₁ f₀ hK₂ f.hom hf hq.symm mu) g
  have hHeight (mu : ComplexCharacterParameter F Q₁) (g : E) :
      hK₁.heightPower mu (π g) = hK₂.heightPower (parameterRestrict f.hom mu) (π g) := by
    simpa only [parameterTwist, one_mul] using
      congrFun (coverParameterTwist_restrict_of_comp_eq hK₁ hK₂ π f.hom hf (fun _ => 1) mu) g
  have hOperator (f₀ : E → ℂ) (lam : ComplexCharacterParameter F P) (g : E) :
      intertwiningOperator hKP hK₁ π σ iU l iV₁ jV₁ c₁ proj₁ n f₀ lam g =
        intertwiningOperator hKP hK₂ π σ iU l iV₂ jV₂ c₂ proj₂ n f₀ lam g := by
    let rad₁ := iV₁ ≫ q₁
    let rad₂ := iV₂ ≫ q₂
    let lift₁ := coverRepresentedRadicalLift iV₁ jV₁
    let lift₂ := coverRepresentedRadicalLift iV₂ jV₂
    have hInt := coverIntertwiningIntegralRangeTransport hKP hKP π σ iU iU rad₁ rad₂ lift₁ lift₂ n rfl hV
      hLift f₀ lam lam rfl
    unfold intertwiningOperator
    change _ * intertwiningIntegral hKP π σ iU rad₁ lift₁ n f₀ lam g =
      _ * intertwiningIntegral hKP π σ iU rad₂ lift₂ n f₀ lam g
    rw [hInt, hW lam, ← (parameterRestrict f.hom).map_neg (weylParameter l c₁ proj₁ lam), hHeight]
  obtain ⟨Rm, hRm⟩ := hMreg
  obtain ⟨m, e, O, hO, hne, hEq⟩ := hcmp φ b Db hφ hb EP DP hEP hEPreg ψ coeff Dc hψ₂ hcoeff
    ⟨Rm, fun lam hlam g => by
      rw [← hRm lam hlam g]
      exact Finset.sum_congr rfl fun i _ => by rw [hOperator]⟩ T
  refine ⟨m, e, O, hO, hne, fun x hx => ⟨hTreg _ ?_, fun g => ?_⟩⟩
  · rw [← hW]
    exact (hEq x hx).1
  · rw [(hEq x hx).2 g]
    exact Finset.sum_congr rfl fun i _ => by rw [he, ← hW]

end Langlands.Covering.CentralCover
