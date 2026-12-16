import Langlands.Covering.KazhdanPatterson.KPRankTwoHilbertGram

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
variable {I : Type} {A B C : I → Bool → Bool → ℝ → ℝ → ℂ} {m : ℂ} {F G : ℝ → ℂ}

/-- Integrable tails of all four diagonals, including the two pole numerators. -/
def WeylTail (A : I → Bool → Bool → ℝ → ℝ → ℂ) : Prop :=
  ∀ x y, HasLineTail fun i t => A i x y t t

private theorem WeylCutoff.diag (ha : WeylCutoff A m F) (i : I) (x : Bool) (t : ℝ) :
    A i x x t t = A i false false t t := by
  cases x
  · rfl
  · exact (ha.2.1 i t).symm

private theorem WeylCutoff.tail_of_self (ha : WeylCutoff A m F)
    (h : ∀ i x y t, 2 * ‖A i x y t t‖ ≤ ‖A i x x t t‖ + ‖A i y y t t‖) :
    HasLineTail fun i t => A i false false t t := by
  apply ha.tail
  intro i x y t
  have h' := h i x y t
  rw [ha.diag i x t, ha.diag i y t] at h'
  linarith

theorem WeylTail.of_mixed (ha : WeylCutoff A m F) (hb : WeylCutoff B m G)
    (h₁ : ∀ i x y t, 2 * ‖A i x y t t‖ ≤ ‖A i x x t t‖ + ‖A i y y t t‖)
    (h₂ : ∀ i x y t, 2 * ‖B i x y t t‖ ≤ ‖B i x x t t‖ + ‖B i y y t t‖)
    (h₃ : ∀ i x y t, 2 * ‖C i x y t t‖ ≤ ‖A i x x t t‖ + ‖B i y y t t‖) : WeylTail C := by
  intro x y
  refine (ha.tail_of_self h₁).add_bound (hb.tail_of_self h₂) fun i t => ?_
  have h' := h₃ i x y t
  rw [ha.diag i x t, hb.diag i y t] at h'
  exact (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans h'

theorem WeylTail.numerator (h : WeylTail A) (ha : WeylCutoff A m F) (x y : Bool)
    (hl : PoleLocal fun i t => A i x y t t) : IsPoleNumerator fun i t => A i x y t t :=
  hl.numerator (fun i => (ha.1 i x y).continuous.comp (continuous_id.prodMk continuous_id)) (h x y)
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
/-- Apply the diagonal formula to both self pairings and to the mixed one,
using the sign action to identify the three sets of Weyl labels. -/
theorem ExactPairings.weylCutoff_tail (α : characterLattice T) (hα : simpleRelativeRoots i ν = {α})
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
      rightConvolution F G v (E j (imaginaryParameter F _ t)) g = B' j (imaginaryParameter F _ t) g) :
    let x := corootPath (L J).e er
    let Y := corootVector D α
    let W := fun j => weylGram hG hi D J hK rho hs hc proj (fun S => (L S).measure) (fun S => (L S).n)
      (fun S => (L S).e) (fun S => (L S).β) Z.c (A j) (A' j) x
    ∃ (σ : ∀ j, Bool ≃ Fin ((A j).size J)) (σ' : ∀ j, Bool ≃ Fin ((A' j).size J)),
      (∀ j b y, realWeylParameter l[J] ((A j).cw J (σ j b)) (proj J) (er y).val = (er (lineAction b y)).val) ∧
      (∀ j b y, realWeylParameter l[J] ((A' j).cw J (σ' j b)) (proj J) (er y).val = (er (lineAction b y)).val) ∧
      WeylTail (fun j b b' => W j (σ j b) (σ' j b')) ∧
      WeylCutoff (fun j b b' => W j (σ j b) (σ' j b')) ((Z.haarFactor : ℂ) * (4 * π : ℂ) * (κ : ℂ) ^ 2)
        (fun R => continuousDiagonal (discreteSpectrum F G hG) (canonicalRow hG u) (canonicalRow hG v)
          (canonicalHeightCutoff hG hi hK₀ hρ α Y R)) := by
  intro x Y W
  obtain ⟨σ, τ, hσ, hτ, hst⟩ := ExactPairings.weylCutoff hG hi hν D J hK rho hs hc proj er hρ hK₀ L Z
    α hα hY h hN hr he hu hv A A' huB hvB
  refine ⟨σ, τ, hσ, hτ, ?_, hst⟩
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hss⟩ := ExactPairings.weylCutoff hG hi hν D J hK rho hs hc proj er hρ hK₀ L Z
    α hα hY h hN hr he hu hu A A huB huB
  obtain ⟨τ₁, τ₂, hτ₁, hτ₂, htt⟩ := ExactPairings.weylCutoff hG hi hν D J hK rho hs hc proj er hρ hK₀ L Z
    α hα hY h hN hr he hv hv A' A' hvB hvB
  have hs₁ : σ₁ = σ := funext fun j => weylIndex_unique hG hi D J hK rho hs hc proj er (A j) _ _ (hσ₁ j) (hσ j)
  have hs₂ : σ₂ = σ := funext fun j => weylIndex_unique hG hi D J hK rho hs hc proj er (A j) _ _ (hσ₂ j) (hσ j)
  have ht₁ : τ₁ = τ := funext fun j => weylIndex_unique hG hi D J hK rho hs hc proj er (A' j) _ _ (hτ₁ j) (hτ j)
  have ht₂ : τ₂ = τ := funext fun j => weylIndex_unique hG hi D J hK rho hs hc proj er (A' j) _ _ (hτ₂ j) (hτ j)
  subst σ₁ σ₂ τ₁ τ₂
  apply WeylTail.of_mixed hss htt
  · exact fun j b b' t => weylGram_bound hG hi D J hK rho hs hc proj er L Z hL (A j) (A j) (σ j b) (σ j b') t t
  · exact fun j b b' t => weylGram_bound hG hi D J hK rho hs hc proj er L Z hL (A' j) (A' j) (τ j b) (τ j b') t t
  · exact fun j b b' t => weylGram_bound hG hi D J hK rho hs hc proj er L Z hL (A j) (A' j) (σ j b) (τ j b') t t

end Langlands.KazhdanPatterson.RankTwoMoments
