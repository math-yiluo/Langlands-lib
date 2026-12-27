import Langlands.Stabilization.Global.HeckeSimpleSystems
import Langlands.Stabilization.Global.HeckeSpectralImage
import Langlands.Stabilization.Global.HeckeGlobalSupport
import Langlands.Stabilization.Global.HeckeFamilyFrames
import Langlands.Stabilization.Global.CompatibleFamilyProof
import Langlands.Stabilization.Global.HeckeFamilyProof
import Langlands.Stabilization.Global.HeckeMultiplicityProof
import Langlands.Stabilization.Global.OrbitSumsProof
import Langlands.Stabilization.Global.HeckePositiveProof
import Langlands.Stabilization.Global.HeckeWeightsProof
import Langlands.Stabilization.Global.HeckeExhaustionProof
import Langlands.Stabilization.Global.PlaceTestsProof
import Langlands.Stabilization.Global.HeckeFamilyProductProof
import Langlands.Stabilization.Global.HeckeLocalProof
import Langlands.Stabilization.Global.HeckeProductRowsProof
import Langlands.Stabilization.Global.HeckeProductBlocksProof

/-! # Comparison outside the simultaneous parameter image -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 4200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Analysis.OperatorIdeals
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL Langlands.Endoscopy.Data
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeOrigin HeckeDisplayed HeckeRealization
open Spectral.AdelicTwist.Stability
universe r u v w z i p b m y
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
  [Algebra F E] {C : CuspidalData.{z}} {n : ℕ} {X : HeckeStage F}
  {Φ : HeckeParameter X E C n}

namespace HeckeSystem.SimpleFamily
variable {Idx : Type} {W : Type} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {B : HeckeSystem X Idx}
  {C' : ℝ → B.Classes} (J : B.SimpleFamily Φ C' L a)

/-- The weighted traces have finite support on a given compatible family
whenever the compressions are trace class. -/
theorem sum_traced (t : ℝ) (c : X.U.CA X.D) (ht : J.Traceable t c) (Y : J.system.Fam) :
    HasSum (fun j => J.traced t c j Y)
      (∑ j ∈ B.support J.datum J.ell J.σ Y, J.traced t c j Y) := by
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  have hy : Y.val j = 0 := not_not.mp fun h => hj ((Set.Finite.mem_toFinset _).2 h)
  have hz : B.representatives J.datum J.ell J.σ Y j = 0 := by
    apply Subtype.ext
    change (Y.val j).val = 0
    rw [hy]
    rfl
  unfold traced
  split_ifs with h
  · rw [hz]
    obtain ⟨R, hR, _⟩ := (J.stage ⟨j,h⟩).D.existsUnique_isTrace (B.M j).T.transfer.val t c
      (ht ⟨j,h⟩)
    exact (congrArg (B.iota j * ·) ((hR 0).2.symm.trans (map_zero R))).trans (mul_zero _)
  · rfl

theorem off_image {t : ℝ} {c : X.U.CA X.D} {A : X.U.ClassParts X.D}
    (hf : B.FamilyIdentity J.datum J.ell J.σ id A (C' t)) (hz : X.component id A c = 0)
    (hp : ∀ j, j ∉ J.simple → ∀ f : (B.Y j).D.space, f.val ∈ (B.Y j).D.symmetric (J.σ j) →
      (B.Y j).component (B.M j).T.transfer.val (C' t j) c f = 0)
    (hr : ∀ j : J.simple, (J.stage j).Reduced t c) : J.OffImage t c := by
  have he (Y : J.system.Fam) (j : Idx) :
      B.iota j * (B.Y j).component (B.M j).T.transfer.val (C' t j) c
        (B.representatives J.datum J.ell J.σ Y j) = J.traced t c j Y := by
    have hs : (B.representatives J.datum J.ell J.σ Y j).val ∈
        (B.Y j).D.symmetric (J.σ j) := (Y.val j).property
    by_cases hj : j ∈ J.simple
    · have r := hr ⟨j, hj⟩
      rw [traced, dite_eq_left hj]
      exact congrArg (B.iota j * ·) ((r.stable _ hs).symm.trans (r.trace _).2)
    · rw [traced, dite_eq_right hj, hp j hj _ hs, mul_zero]
  refine ⟨hp, hr, he, fun Y => ?_⟩
  obtain ⟨f, hm⟩ := Y.property.2
  have hc := DFunLike.congr_fun (hf f Y hm) c
  have h0 : Finsupp.mapDomain id (A f) c = 0 := LinearMap.congr_fun hz f
  simp only [h0, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hc
  have hs : 0 = ∑ j ∈ B.support J.datum J.ell J.σ Y, J.traced t c j Y :=
    hc.trans (Finset.sum_congr rfl fun j _ => he Y j)
  rw [hs]
  exact J.sum_traced t c (fun j g => ((hr j).trace g).1) Y

theorem product_laws : ProductLemmas.{0,0,0,0,0,i,p,b,m,y} :=
  ⟨placeTests, heckeFamilyProduct, heckeLocal, heckeProductRows, leadingOrbitSums, heckePositive⟩

/-- Use one choice of irreducible models at the specified excluded label. -/
theorem exclude (D : J.Frames) (t : ℝ) (c : X.U.CA X.D) (ho : J.OffImage t c)
    (M : J.Models t c)
    (hm : FamilySystem.PositiveExpansion.Localizes.{0,0,0,0,0,i,p,b,m,y} (J.expansion t c M)) :
    J.Exclusion t c := by
  have ht := D.resolutions.traceable t c
  have h := (heckeWeights heckeMultiplicity leadingOrbitSums heckePositive J t c ht).2 M
  have hi := ((heckeProductBlocks product_laws (J.expansion t c M) (h.2.1 (D.bounded t c))).2 hm).1
  have h0 := D.resolutions.empty_of_offImage t c heckeWeights heckeMultiplicity leadingOrbitSums
    heckePositive (D.spectralBounds t c) ho M hi
  exact ⟨ho, fun e => (h0 e).1, fun e => (h0 e).2⟩

theorem support_of_exclusion
    (h : ∀ t, 0 ≤ t → ∀ c, ¬ Φ.Occurs t c → J.Exclusion t c) (j : J.simple) :
    (J.stage j).Supported ∧ (J.stage j).Exhaustive := by
  refine ⟨fun t ht c hc f hf => ?_, fun t ht c hc => (h t ht c hc).empty j⟩
  have a := h t ht c hc
  have r := a.comparison.reduction j
  have hv := (r.trace f).2.trans (a.trace j f)
  exact ⟨hv, (r.stable f hf).symm.trans hv⟩

end HeckeSystem.SimpleFamily

namespace HeckeDiagram.Twisted
variable {Idx : Type u} {A : Diagram.{r,u} F Idx} {D : HeckeDiagram A}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
  {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} (P : D.Twisted B)

/-- The ambient part of the argument, before any use of induction on the
standard degree. The same forms occur in both expansions. -/
structure SpectralExpansion (Φ : HeckeParameter X E C n) (N : AdelicSpectralNorms T)
    (d : I → ℂ) (O : AutomorphicModel X.D) where
  inputs : HeckeSpectralImage.Inputs Φ B N d
  forms : ∀ i, d i ≠ 0 → HeckeConstituent.FromForms O (S.rep i)
  chart : X.TestChart T K
  e : X.D.space ≃ T.Test
  same : ∀ f, (e f).val = f.val
  L : ℝ → X.D.space →ₗ[ℂ] ℂ
  U : ℝ → X.U.LevelParts X.D
  W : ℝ → X.U.ClassParts X.D
  U' : ℝ → P.system.Levels
  W' : ℝ → P.system.Classes
  stabilization : P.system.Stabilizes L U P.forms
  expansions : P.system.Expansions L U P.forms W U' W'
  comparison : P.system.Specializes Φ id W W'
  shell : ∀ V (a : Display (X := X) S d V) t, ∃ Q, AtShell e N a t (L t) Q ∧
    ∀ f, U t V f = (Q f).mapDomain (family N a t)

namespace SpectralExpansion
variable {P} {N : AdelicSpectralNorms T} {d : I → ℂ} {O : AutomorphicModel X.D}
  (Y : P.SpectralExpansion Φ N d O) (hc : HeckeConstituentStatement.{v,w})

include hc in
theorem support (t : ℝ) (ht : 0 ≤ t) : HeckeSupported.Support Φ O (Y.U t) (Y.W t) t := by
  apply Y.inputs.support O hc Y.forms Y.e Y.same Y.chart.level (Y.expansions.trace t ht)
  intro V hv
  let a := HeckeTransferred.display Y.chart Y.inputs.aligned Y.inputs.identity V hv
  exact ⟨a, Y.shell V a t⟩

include hc in
theorem single (hu : HeckeSpectralImage.LevelUnique Φ O) : Φ.Single O Y.U Y.W :=
  HeckeSpectralImage.single Φ O Y.inputs.rigid hu Y.expansions.trace (Y.support hc)

variable {Z : P.SimpleSites} {R : HeckeRanks F E C} (Q : Z.Spectra Φ R) (h : D.Inputs)
  (hr : HeckeRealizationStatement.{v,w}) (hl : HeckeRealization.Laws.{v,w})

include Q in
theorem identity (t : ℝ) (ht : 0 ≤ t) :
    let J := Z.family Φ h Y.W'
    P.system.FamilyIdentity J.datum J.ell J.σ id (Y.W t) (Y.W' t) := by
  let J := Z.family Φ h Y.W'
  exact (heckeFamily.{0,0,0,0,0,0,0} heckeLevels familyProjection P.system J.datum J.ell J.σ
    Y.stabilization.admissible Q.symmetric).2.2.2.2 id _ _
      (fun j => (Y.expansions.stable t ht j).stable) (Y.comparison.classes t ht)

include hc Q hr hl in
theorem off (hb : R.Below n) (t : ℝ) (ht : 0 ≤ t) (c : X.U.CA X.D) (hn : ¬ Φ.Occurs t c) :
    (Z.family Φ h Y.W').OffImage t c := by
  apply (Z.family Φ h Y.W').off_image (Y.identity Q h t ht) ((Y.support hc t ht).2.2.2 c hn)
  · exact Q.no_product Y.expansions hb Y.inputs.separates t ht c hn
  · exact fun j => (Q.reduce h Y.expansions hr hl hb Y.inputs.separates t ht c hn j).2.2.2

variable (D₀ : (Z.family Φ h Y.W').Frames)
  (M : HeckeSystem.SimpleFamily.LocalModels.{z,0,0,i,p,b,m,y} (Z.family Φ h Y.W'))

include hc Q hr hl D₀ M in
theorem exclusion (hb : R.Below n) (t : ℝ) (ht : 0 ≤ t) (c : X.U.CA X.D) (hn : ¬ Φ.Occurs t c) :
    (Z.family Φ h Y.W').Exclusion t c := by
  obtain ⟨a, ha⟩ := M t ht c hn
  exact (Z.family Φ h Y.W').exclude D₀ t c (Y.off hc Q h hr hl hb t ht c hn) a ha

include hc Q hr hl D₀ M in
theorem conclusion (hb : R.Below n) (j : Z.simple) :
    let G := (Z.family Φ h Y.W').stage j
    G.Supported ∧ G.Exhaustive ∧ G.Decomposition ∧
      ∀ t, 0 ≤ t → G.ParameterExpansion t ((D.C (P.site j.val)).invariant t) G.invariant ∧
        G.ParameterExpansion t (D.residual (P.site j.val) t) G.stable := by
  let J := Z.family Φ h Y.W'
  let G := J.stage j
  have hse := J.support_of_exclusion (Y.exclusion hc Q h hr hl D₀ M hb) j
  have hx := heckeExhaustion.{z,0} G Y.inputs.rigid.injective
  let _ := Z.affine j.val
  let _ := Z.finiteType j.val
  have hp := ((Z.ordinary j).partition_of_spherical heckePartition (Q.model j).spherical).2
    G.T.transfer.val
  refine ⟨hse.1, hse.2, hx.1 hse.2 hp, fun t ht => ?_⟩
  exact hx.2 heckeLevels heckeDescent heckeTerm heckeSum heckeComparison hse.1 R t ht
    (Z.properSystem Φ R h j t ht (Q.products j t ht) Y.expansions)

end SpectralExpansion
end HeckeDiagram.Twisted

/-- Compare all compatible families first. Lower degrees give the trace
identity off the image. Local character inputs then give exhaustion. -/
def HeckeOffImageStatement : Prop :=
  HeckeConstituentStatement.{v,w} → HeckeRealizationStatement.{v,w} → HeckeRealization.Laws.{v,w} →
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{z}} {n : ℕ}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {O : AutomorphicModel X.D}
    (Φ : HeckeParameter X E C n) (Y : P.SpectralExpansion Φ N d O)
    (Z : P.SimpleSites) (R : HeckeRanks F E C) (_Q : Z.Spectra Φ R) (h : D.Inputs),
    let J := Z.family Φ h Y.W'
    (∀ t, 0 ≤ t → HeckeSupported.Support Φ O (Y.U t) (Y.W t) t ∧
      P.system.FamilyIdentity J.datum J.ell J.σ id (Y.W t) (Y.W' t)) ∧
    (HeckeSpectralImage.LevelUnique Φ O → Φ.Single O Y.U Y.W) ∧
    (R.Below n → (∀ t, 0 ≤ t → ∀ c, ¬ Φ.Occurs t c → J.OffImage t c) ∧
      (J.Frames → HeckeSystem.SimpleFamily.LocalModels.{z,0,0,i,p,b,m,y} J →
        (∀ t, 0 ≤ t → ∀ c, ¬ Φ.Occurs t c → J.Exclusion t c) ∧
        ∀ j : Z.simple, let G := J.stage j
          G.Supported ∧ G.Exhaustive ∧ G.Decomposition ∧
            ∀ t, 0 ≤ t → G.ParameterExpansion t ((D.C (P.site j.val)).invariant t) G.invariant ∧
              G.ParameterExpansion t (D.residual (P.site j.val) t) G.stable))

end Langlands.Stabilization.Global
