import Langlands.Covering.KazhdanPatterson.KPRankTwoExactLine
import Langlands.Covering.KazhdanPatterson.KPRankTwoDiagonalAsymptotic

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped _root_.Topology
open scoped Real
section
variable {Ix : Type} (W : Ix → Bool → Bool → ℝ → ℝ → ℂ)

/-- The two equal-sign derivatives in the constant term of the diagonal. -/
def weylDensity (j : Ix) (t : ℝ) : ℂ :=
  (deriv (fun x => W j false false x t) t - deriv (fun x => W j true true x t) t) / Complex.I

/-- A cutoff with four smooth Weyl coefficients, normalized by `m`.
The truncated family is retained only through its diagonal expansion and
its comparison to the cutoff. -/
def WeylCutoff (m : ℂ) (F : ℝ → ℂ) : Prop :=
  (∀ j b b', ContDiff ℝ 1 (fun p : ℝ × ℝ => W j b b' p.1 p.2)) ∧
  (∀ j t, W j false false t t = W j true true t t) ∧
  ∃ P : ℝ → Ix → ℝ → ℂ,
    DiagonalExpansion P (fun i t => W i false false t t) (weylDensity W)
      (fun i t => W i false true t t) (fun i t => W i true false t t) ∧
    Tendsto (fun R => lineSum (P R) / m - F R) atTop (𝓝 0)

variable {W} {m : ℂ} {F : ℝ → ℂ}

theorem WeylCutoff.asymptotic (h : WeylCutoff W m F)
    (hc : IsPoleNumerator fun i t => W i false true t t)
    (hd : IsPoleNumerator fun i t => W i true false t t) :
    SeriesIntegrable volume (weylDensity W) ∧
    Tendsto (fun R : ℝ => F R - (R : ℂ) * (2 * lineSum (fun i t => W i false false t t) / m)) atTop
      (𝓝 ((lineSum (weylDensity W) + π * ∑' i, W i false true 0 0) / m)) := by
  obtain ⟨-, -, P, hP, ht⟩ := h
  exact ⟨(hP.integrable hc hd).2, hP.cutoff hc hd ht⟩
end
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  (J : ArthurTruncation.StandardIndex hG hi ν)
variable {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (proj : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots)

local notation "H" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)
local notation "AI" => ArthurTruncation.StandardIndex hG hi ν
local notation "P[" S "]" => Standard.parabolicScheme i ν (ArthurTruncation.StandardIndex.roots S)
local notation "M[" S "]" => Standard.leviScheme i ν (ArthurTruncation.StandardIndex.roots S)
local notation "p[" S "]" => Standard.parabolicHom i ν (ArthurTruncation.StandardIndex.roots S)
local notation "l[" S "]" => Standard.leviToParabolic i ν (ArthurTruncation.StandardIndex.roots S)
local notation "u[" S "]" => Standard.unipotentToParabolic i ν (ArthurTruncation.StandardIndex.roots S)
open scoped Classical TensorProduct
attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "X₁" => (Fin 1 → ℝ)
variable (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (Standard.parabolicHom i ν J.roots))
variable (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (L : ∀ S : ArthurTruncation.StandardIndex hG hi ν, LeviChart hG hi S hK)
  (Z : CentreChart (F := F) (i := i))
variable {Ix : Type} [MeasurableSpace Ix] [MeasurableSingletonClass Ix] [Countable Ix] {κ : ℝ}
  {E B B' : Ix → ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → AdelicGroupPoints F G → ℂ}
  {φ : Ix → AdelicGroupPoints F G → ℂ} {u v : C_c(AdelicGroupPoints F G, ℂ)}

include hν in
/-- For two convolutions of the same inducing basis the four coefficients
are the actual inducing pairings in the Weyl order determined by the line. -/
theorem ExactPairings.weylCutoff (α : characterLattice T) (hα : simpleRelativeRoots i ν = {α})
    (hY : 0 < RealTorusSpace.eval T α (corootVector D α))
    (h : ExactPairings hG hi D J hK rho hs hc proj er hρ hK₀ L α)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (he : EisensteinLineExpansion hG er κ E)
    (hu : IsAdelicTestFunction F G u) (hv : IsAdelicTestFunction F G v)
    (A : ∀ j, StandardExpansion hG hi D J hK rho hs hc proj (φ j) u (B j))
    (A' : ∀ j, StandardExpansion hG hi D J hK rho hs hc proj (φ j) v (B' j))
    (huB : ∀ j (t : RealCharacterParameter F P[J]) g,
      rightConvolution F G u (E j (imaginaryParameter F _ t)) g = B j (imaginaryParameter F _ t) g)
    (hvB : ∀ j (t : RealCharacterParameter F P[J]) g,
      rightConvolution F G v (E j (imaginaryParameter F _ t)) g = B' j (imaginaryParameter F _ t) g) :
    let x := corootPath (L J).e er
    let Y := corootVector D α
    let W := fun j => weylGram hG hi D J hK rho hs hc proj (fun S => (L S).measure) (fun S => (L S).n)
      (fun S => (L S).e) (fun S => (L S).β) Z.c (A j) (A' j) x
    ∃ (σ : ∀ j, Bool ≃ Fin ((A j).size J)) (σ' : ∀ j, Bool ≃ Fin ((A' j).size J)),
      (∀ j b y, realWeylParameter l[J] ((A j).cw J (σ j b)) (proj J) (er y).val = (er (lineAction b y)).val) ∧
      (∀ j b y, realWeylParameter l[J] ((A' j).cw J (σ' j b)) (proj J) (er y).val = (er (lineAction b y)).val) ∧
      WeylCutoff (fun j b b' => W j (σ j b) (σ' j b')) ((Z.haarFactor : ℂ) * (4 * π : ℂ) * (κ : ℂ) ^ 2)
        (fun R => continuousDiagonal (discreteSpectrum F G hG) (canonicalRow hG u) (canonicalRow hG v)
          (canonicalHeightCutoff hG hi hK₀ hρ α Y R)) := by
  intro x Y W
  obtain ⟨R₀, hR⟩ := h Z
  choose σ σ' hσ hσ' ha hcross hdiag using fun j => hR (A j) (A' j)
  obtain ⟨hp, ht⟩ := lineGram_truncation hG hi hν D J hK er hρ hK₀ L Z Y E B B' u v huB hvB
    α hα hY he hN hr hu hv
  refine ⟨σ, σ', hσ, hσ', ?_, ha, lineGram hG hi D J hK er hρ hK₀ L Z Y B B', ?_, ht⟩
  · exact fun j b b' => weylGram_smooth hG hi D J hK rho hs hc proj (fun S => (L S).measure)
      (fun S => (L S).n) (fun S => (L S).e) (fun S => (L S).β) Z.c (A j) (A' j) (σ j b) (σ' j b') x
  · exact DiagonalExpansion.of_exact hdiag hcross hp

end Langlands.KazhdanPatterson.RankTwoMoments
