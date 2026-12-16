import Langlands.Covering.KazhdanPatterson.KPRankTwoGramTail
import Langlands.Covering.KazhdanPatterson.KPRankTwoWordAsymptotic
import Langlands.Global.ArthurTruncationL2Reduction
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
variable {Ix : Type} {κ : ℝ}
  {E B B' : Ix → ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → AdelicGroupPoints F G → ℂ}
  {φ : Ix → AdelicGroupPoints F G → ℂ} {u v : C_c(AdelicGroupPoints F G, ℂ)}

variable {W : Type} {U : List (W × ℕ × ℤ) → C_c(AdelicGroupPoints F G, ℂ)}
  {z : Ix → ℝ → W → Pair}
local notation "Words" => List (W × ℕ × ℤ)

/-- Word covariance of the convolved Eisenstein family on the relative line.
Only the first factor of the mixed pairing is modified. -/
def LineWordAction (E : Ix → Λ → H → ℂ) (u : C_c(H, ℂ)) (U : Words → C_c(H, ℂ))
    (z : Ix → ℝ → W → Pair) : Prop :=
  ∀ l j (t : ℝ) g, let x := imaginaryParameter F P[J] (er (fun _ => t)).val
    rightConvolution F G (U l) (E j x) g = word l (z j t) * rightConvolution F G u (E j x) g

include hν in
private theorem lineGram_mul (Y : V T) {B₁ : Ix → Λ → H → ℂ} (c : Ix → ℝ → ℂ)
    (h : ∀ j (t : ℝ) g, let x := imaginaryParameter F P[J] (er (fun _ => t)).val
      B₁ j x g = c j t * B j x g) (R : ℝ) (j : Ix) (t : ℝ) :
    lineGram hG hi D J hK er hρ hK₀ L Z Y B₁ B' R j t =
      c j t * lineGram hG hi D J hK er hρ hK₀ L Z Y B B' R j t := by
  let x := imaginaryParameter F P[J] (er (fun _ => t)).val
  have he (q : NormOneRationalQuotient F G) :
      normOneTruncation hG hi D hK₀ hρ (R • Y) (fun y => B₁ j x y) q.out =
      c j t * normOneTruncation hG hi D hK₀ hρ (R • Y) (fun y => B j x y) q.out := by
    rw [normOneTruncation_restrict hG hi D hK₀ hρ hν _ (B₁ j x),
      normOneTruncation_restrict hG hi D hK₀ hρ hν _ (B j x), funext (h j t), truncation_const_mul]
  unfold lineGram truncatedGram
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  simp only [truncatedPath, corootPath_apply]
  rw [he q, mul_assoc]

variable [MeasurableSpace Ix] [MeasurableSingletonClass Ix] [Countable Ix]

include hν in
/-- Scalar covariance on the line suffices for the weighted comparison.
No scattering expansion for the translated tests is used. -/
theorem lineGram_word (α : characterLattice T) (hα : simpleRelativeRoots i ν = {α})
    (Y : V T) (hY : 0 < RealTorusSpace.eval T α Y) (he : EisensteinLineExpansion hG er κ E)
    (hN : 0 < N) (hr : IsClosedSubgroup rho)
    (huB : ∀ j (t : RealCharacterParameter F P[J]) g,
      rightConvolution F G u (E j (imaginaryParameter F _ t)) g = B j (imaginaryParameter F _ t) g)
    (hvB : ∀ j (t : RealCharacterParameter F P[J]) g,
      rightConvolution F G v (E j (imaginaryParameter F _ t)) g = B' j (imaginaryParameter F _ t) g)
    (hU : ∀ l, IsAdelicTestFunction F G (U l)) (hv : IsAdelicTestFunction F G v)
    (hz : LineWordAction hG hi J er E u U z) (l : Words) :
    Tendsto (fun R => lineSum (fun j t => word l (z j t) * lineGram hG hi D J hK er hρ hK₀ L Z Y B B' R j t) /
      ((Z.haarFactor : ℂ) * (4 * π : ℂ) * (κ : ℂ) ^ 2) -
      continuousDiagonal (discreteSpectrum F G hG) (canonicalRow hG (U l)) (canonicalRow hG v)
        (canonicalHeightCutoff hG hi hK₀ hρ α Y R)) atTop (𝓝 0) := by
  let B₁ := fun (j : Ix) (x : Λ) => rightConvolution F G (U l) (E j x)
  have ht := (lineGram_truncation hG hi hν D J hK er hρ hK₀ L Z Y E B₁ B' (U l) v
    (fun _ _ _ => rfl) hvB α hα hY he hN hr (hU l) hv).2
  have heq (j : Ix) (t : ℝ) (g : H) : let x := imaginaryParameter F P[J] (er (fun _ => t)).val
      B₁ j x g = word l (z j t) * B j x g := by
    dsimp only [B₁]
    rw [hz l j t g, huB]
  refine ht.congr' (Eventually.of_forall fun R => ?_)
  simp only [lineSum, lineGram_mul hG hi hν D J hK er hρ hK₀ L Z Y (B' := B') (fun j t => word l (z j t)) heq]

include hν in
/-- A word asymptotic on the ordinary continuous height cutoff, conditional
only on local estimates for the two crossed coefficients once the action
and the standard expansions of the original pair are given. -/
theorem ExactPairings.word_asymptotic (α : characterLattice T) (hα : simpleRelativeRoots i ν = {α})
    (hY : 0 < RealTorusSpace.eval T α (corootVector D α))
    (h : ExactPairings hG hi D J hK rho hs hc proj er hρ hK₀ L α)
    (hL : ChartL2 hG hi J hK rho hs hc (L J))
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (he : EisensteinLineExpansion hG er κ E)
    (hu : IsAdelicTestFunction F G u) (hv : IsAdelicTestFunction F G v)
    (A : ∀ j, StandardExpansion hG hi D J hK rho hs hc proj (φ j) u (B j))
    (A' : ∀ j, StandardExpansion hG hi D J hK rho hs hc proj (φ j) v (B' j))
    (huB : ∀ j (t : RealCharacterParameter F P[J]) g,
      rightConvolution F G u (E j (imaginaryParameter F _ t)) g = B j (imaginaryParameter F _ t) g)
    (hvB : ∀ j (t : RealCharacterParameter F P[J]) g,
      rightConvolution F G v (E j (imaginaryParameter F _ t)) g = B' j (imaginaryParameter F _ t) g)
    (hU : ∀ l, IsAdelicTestFunction F G (U l)) (hz : LineWordAction hG hi J er E u U z)
    (hz' : ∀ j w, UnitaryLine fun t => z j t w) :
    let x := corootPath (L J).e er
    let Y := corootVector D α
    let W := fun j => weylGram hG hi D J hK rho hs hc proj (fun S => (L S).measure) (fun S => (L S).n)
      (fun S => (L S).e) (fun S => (L S).β) Z.c (A j) (A' j) x
    ∃ (σ : ∀ j, Bool ≃ Fin ((A j).size J)) (σ' : ∀ j, Bool ≃ Fin ((A' j).size J)),
      (∀ j b y, realWeylParameter l[J] ((A j).cw J (σ j b)) (proj J) (er y).val = (er (lineAction b y)).val) ∧
      (∀ j b y, realWeylParameter l[J] ((A' j).cw J (σ' j b)) (proj J) (er y).val = (er (lineAction b y)).val) ∧
      (PoleLocal (fun j t => W j (σ j false) (σ' j true) t t) →
       PoleLocal (fun j t => W j (σ j true) (σ' j false) t t) →
       LineAsymptotic atTop id (fun R l =>
        continuousDiagonal (discreteSpectrum F G hG) (canonicalRow hG (U l)) (canonicalRow hG v)
          (canonicalHeightCutoff hG hi hK₀ hρ α Y R) -
        weylAtom z (fun j t => W j (σ j false) (σ' j true) t t)
          ((Z.haarFactor : ℂ) * (4 * π : ℂ) * (κ : ℂ)^2) l)) := by
  intro x Y W₀
  obtain ⟨σ, τ, hσ, hτ, ht, hw⟩ := ExactPairings.weylCutoff_tail hG hi hν D J hK rho hs hc proj er hρ hK₀ L Z
    α hα hY h hL hN hr he hu hv A A' huB hvB
  refine ⟨σ, τ, hσ, hτ, fun hc₀ hd₀ => ?_⟩
  obtain ⟨R₀, hR⟩ := h Z
  choose σ₁ τ₁ hσ₁ hτ₁ ha hcross hdiag using fun j => hR (A j) (A' j)
  have hs₁ : σ₁ = σ := funext fun j => weylIndex_unique hG hi D J hK rho hs hc proj er (A j) _ _ (hσ₁ j) (hσ j)
  have ht₁ : τ₁ = τ := funext fun j => weylIndex_unique hG hi D J hK rho hs hc proj er (A' j) _ _ (hτ₁ j) (hτ j)
  subst σ₁ τ₁
  have hp := (lineGram_truncation hG hi hν D J hK er hρ hK₀ L Z Y E B B' u v huB hvB
    α hα hY he hN hr hu hv).1
  have hd := DiagonalExpansion.of_exact hdiag hcross hp
  exact hd.lineAsymptotic (ht.numerator hw false true hc₀) (ht.numerator hw true false hd₀) hz'
    (lineGram_word hG hi hν D J hK rho er hρ hK₀ L Z α hα Y hY he hN hr huB hvB hU hv hz)

end Langlands.KazhdanPatterson.RankTwoMoments
