import Langlands.Covering.CentralCoverEisensteinFamilyRegularComparison
import Langlands.Covering.CentralCoverEisensteinCuspidalRows
import Langlands.Global.AdelicEisensteinFamilySourceRange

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
  {G P₁ M₁ U₁ P₂ M₂ U₂ Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A₁ A₂ A' : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P₁.X.left] [IsAffine P₂.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p₁ : P₁ ⟶ G} [IsClosedImmersion p₁.hom.hom.left] {iU₁ : U₁ ⟶ P₁} {l₁ : M₁ ⟶ P₁}
  {a₁ : A₁.toGrp ⟶ M₁} (r₁ : ParabolicRootPresentation p₁ l₁ a₁)
  [Mono r₁.data.i.hom.hom.left] [Fintype (relativeWeylGroup r₁.data.i)]
  [Mono (CommGroupScheme.groupHom r₁.data.f).hom.hom.left]
  (hA₁ : IsSplitTorus A₁.toGrp) (hT₁ : IsSplitTorus r₁.data.T.toGrp)
  {p₂ : P₂ ⟶ G} [IsClosedImmersion p₂.hom.hom.left] {iU₂ : U₂ ⟶ P₂} {l₂ : M₂ ⟶ P₂}
  {a₂ : A₂.toGrp ⟶ M₂} (r₂ : ParabolicRootPresentation p₂ l₂ a₂)
  [Mono r₂.data.i.hom.hom.left] [Fintype (relativeWeylGroup r₂.data.i)]
  [Mono (CommGroupScheme.groupHom r₂.data.f).hom.hom.left]
  (hA₂ : IsSplitTorus A₂.toGrp) (hT₂ : IsSplitTorus r₂.data.T.toGrp)
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iV : V ⟶ Q} {l' : M' ⟶ Q}
  [IsClosedImmersion (iV ≫ q).hom.hom.left]
  {a' : A'.toGrp ⟶ M'} (r' : ParabolicRootPresentation q l' a')
  [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
  [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
  (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp)
  (proj : Q ⟶ M') (n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c₁ : M' ⟶ M₁) (c₂ : M' ⟶ M₂)
  (f : P₂ ≅ P₁)
  {K : Subgroup (AdelicGroupPoints F G)} (hK₁ : IsIwasawaCompact p₁ K) (hK₂ : IsIwasawaCompact p₂ K)
  (hKQ : IsIwasawaCompact q K)
  {E : Type v} [Group E] [TopologicalSpace E]
  (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
  (jU₁ : parabolicUnipotentImage F p₁ iU₁ →* E) (jU₂ : parabolicUnipotentImage F p₂ iU₂ →* E)
  (jV : parabolicUnipotentImage F q iV →* E)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- The regular family comparison passes between two presentations of the
source parabolic with the same represented radical and compatible parameters. -/
def CoverEisensteinFamilySourceRangeStatement : Prop :=
  have := ‹IsClosedImmersion p₂.hom.hom.left›;
  have := ‹IsClosedImmersion p₁.hom.hom.left›;
  have := ‹IsAffine P₂.X.left›;
  have := ‹IsAffine P₁.X.left›;
  f.hom ≫ p₁ = p₂ → SubgroupFunctor.range p₁ = SubgroupFunctor.range p₂ →
  SubgroupFunctor.range (iU₁ ≫ p₁) = SubgroupFunctor.range (iU₂ ≫ p₂) →
  parabolicCoverSubgroup σ iU₂ l₂ jU₂ ≤ parabolicCoverSubgroup σ iU₁ l₁ jU₁ →
  (∀ R lam, r₂.IsRegularParameter hA₂ hT₂ R (parameterRestrict f.hom lam) →
    r₁.IsRegularParameter hA₁ hT₁ R lam) →
  (∀ lam, weylParameter l₂ c₂ proj (parameterRestrict f.hom lam) = weylParameter l₁ c₁ proj lam) →
  CoverFamilyRegularComparison.{u, v, w, z} iU₂ l₂ r₂ hA₂ hT₂ iV l' r' hA' hT' proj n c₂
    hK₂ hKQ π σ jU₂ jV rho hsmooth hcalc →
  CoverFamilyRegularComparison.{u, v, w, z} iU₁ l₁ r₁ hA₁ hT₁ iV l' r' hA' hT' proj n c₁
    hK₁ hKQ π σ jU₁ jV rho hsmooth hcalc

set_option maxHeartbeats 6000000 in
theorem coverEisensteinFamilySourceRange : CoverEisensteinFamilySourceRangeStatement.{u, v, w, z}
    r₁ hA₁ hT₁ r₂ hA₂ hT₂ r' hA' hT' proj n c₁ c₂ f hK₁ hK₂ hKQ π σ jU₁ jU₂ jV rho hsmooth hcalc := by
  intro hf hp hU hSub hRegular hW hcmp Ix _ φ b Db hφ hb EP DP hEP hEPreg Jx _ ψ coeff Dc hψ hcoeff hMreg R
  classical
  let tr := Langlands.Global.parameterRestrictEquiv f
  have hreg (R : ℝ) (mu : ComplexCharacterParameter F P₂) (h : r₂.IsRegularParameter hA₂ hT₂ R mu) :
      r₁.IsRegularParameter hA₁ hT₁ R (tr.symm mu) := by
    apply hRegular
    change r₂.IsRegularParameter hA₂ hT₂ R (tr (tr.symm mu))
    rwa [LinearEquiv.apply_symm_apply]
  have he (f₀ : E → ℂ) (lam : ComplexCharacterParameter F P₁) (g : E) :
      eisensteinSeries hK₁ π σ f₀ lam g = eisensteinSeries hK₂ π σ f₀ (tr lam) g :=
    congrFun (coverEisensteinSeries_restrict_range (π := π) (σ := σ) hK₁ f₀ hK₂ f.hom hf hp.symm lam) g
  have hOperator (f₀ : E → ℂ) (lam : ComplexCharacterParameter F P₁) (g : E) :
      intertwiningOperator hK₁ hKQ π σ iU₁ l₁ iV jV c₁ proj n f₀ lam g =
        intertwiningOperator hK₂ hKQ π σ iU₂ l₂ iV jV c₂ proj n f₀ (tr lam) g := by
    let rad := iV ≫ q
    let lift := coverRepresentedRadicalLift iV jV
    have hInt := coverIntertwiningIntegralRangeTransport hK₁ hK₂ π σ iU₁ iU₂ rad rad lift lift n hU rfl
      (fun x y h => congrArg lift (Subtype.ext h)) f₀ lam (tr lam)
      (coverParameterTwist_restrict_of_comp_eq hK₁ hK₂ π f.hom hf f₀ lam)
    unfold intertwiningOperator
    change _ * intertwiningIntegral hK₁ π σ iU₁ rad lift n f₀ lam g =
      hKQ.heightPower (-weylParameter l₂ c₂ proj (parameterRestrict f.hom lam)) (π g) *
        intertwiningIntegral hK₂ π σ iU₂ rad lift n f₀ (tr lam) g
    rw [hW lam, hInt]
  let b₂ (i : Ix) (mu : ComplexCharacterParameter F P₂) := b i (tr.symm mu)
  let EP₂ (mu : ComplexCharacterParameter F P₂) := EP (tr.symm mu)
  let coeff₂ (i : Jx) (mu : ComplexCharacterParameter F P₂) := coeff i (tr.symm mu)
  have hφ₂ (i : Ix) : IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU₂ l₂ jU₂)
      (K.comap (ofInfinite F G).toMonoidHom) rho (φ i) :=
    ⟨fun x hx => (hφ i).1 x (hSub hx), (hφ i).2⟩
  obtain ⟨Rp, hRp⟩ := hEPreg
  obtain ⟨Rm, hRm⟩ := hMreg
  obtain ⟨m, e, O, hO, hne, hEq⟩ := hcmp φ b₂ (tr.symm ⁻¹' Db) hφ₂
    (fun i => (hb i).comp_linearEquiv tr.symm) EP₂ (tr.symm ⁻¹' DP)
    (fun g => (hEP g).comp_linearEquiv tr.symm)
    ⟨Rp, fun mu hmu g => by
      change EP (tr.symm mu) g = _
      rw [hRp _ (hreg Rp mu hmu) g]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he, LinearEquiv.apply_symm_apply]⟩
    ψ coeff₂ (tr.symm ⁻¹' Dc) hψ (fun i => (hcoeff i).comp_linearEquiv tr.symm)
    ⟨Rm, fun mu hmu g => by
      change _ = ∑ i, coeff i (tr.symm mu) * ψ i g
      rw [← hRm _ (hreg Rm mu hmu) g]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hOperator, LinearEquiv.apply_symm_apply]⟩ R
  refine ⟨m, e.trans tr.symm, O, hO, hne, fun x hx => ?_⟩
  have hw : weylParameter l₂ c₂ proj (e x) = weylParameter l₁ c₁ proj (tr.symm (e x)) := by
    rw [← hW, show parameterRestrict f.hom (tr.symm (e x)) = e x from tr.apply_symm_apply _]
  simpa only [LinearEquiv.trans_apply, EP₂, coeff₂, hw] using hEq x hx

end Langlands.Covering.CentralCover
