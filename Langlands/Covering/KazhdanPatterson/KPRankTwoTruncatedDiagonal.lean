import Langlands.Covering.KazhdanPatterson.KPRankTwoGramRegularity

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped _root_.Topology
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
variable (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (μM : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Measure (AdelicGroupPoints F (Standard.leviScheme i ν S.roots))) (n : ArthurTruncation.StandardIndex hG hi ν → ℕ)
  (e : ∀ S : ArthurTruncation.StandardIndex hG hi ν, (Fin (n S) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
  (β : ∀ S : ArthurTruncation.StandardIndex hG hi ν, (Fin (n S) → ℝ) → ℝ)
  {m : ℕ} (c : Fin m → V T) (μ₁ : Measure (normOneSubgroup F G))
  {v v' : AdelicGroupPoints F G → ℂ} {f f' : C_c(AdelicGroupPoints F G, ℂ)} {B B' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → AdelicGroupPoints F G → ℂ}
  (A : StandardExpansion hG hi D J hK rho hs hc proj v f B)
  (A' : StandardExpansion hG hi D J hK rho hs hc proj v' f' B')
local notation "X₁" => (Fin 1 → ℝ)

include A in
/-- Forget the choices in a standard scattering expansion. -/
theorem StandardExpansion.scattering : HasStandardScattering hG hi hν D J hK rho hs hc proj v f B := by
  exact ⟨A.m, A.vec, A.b, A.DE, A.hvec, A.hb, A.hconv, A.him, A.hE, A.hser, A.size, A.w, A.cw,
    A.hw, A.hinj, A.hsur, A.k, A.ψ, A.a, A.DM, A.hψ, A.him', A.ha, A.hsum⟩

variable (x : ℝ →ₗ[ℝ] (Fin (n J) → ℝ))

/-- Assign the equal and opposite Weyl signs to the four diagonal coefficients. -/
def SignedCompactDiagonal (P : ℝ → ℝ → ℝ → ℂ) (W : Bool → Bool → ℝ → ℝ → ℂ) : Prop :=
  CompactDiagonal P (W false false) (W true true) (W false true) (W true false)

include hν in
/-- The truncated norm-one pairing has the diagonal expansion on all compact intervals
with the scattering coefficients indexed by their actions on the relative line. -/
theorem TruncationEstimate.diagonal (α : characterLattice T) (hJ : J.roots = ∅)
    (hα : simpleFinset ν hG hi \ J.1 = {α})
    (hp : ∀ S, l[S] ≫ proj S = 𝟙 _)
    (er : X₁ ≃ₗ[ℝ] relativeParameterSpace (F := F) p[J])
    (her : ∀ y, realParameterPairing F P[J] (er y).val
      (toCharacterDual F i ν J.roots (corootVector D α)) = y 0)
    (hx : ∀ a, e J (x a) = (er (fun _ => a)).val)
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {d₀ : M[J] ⟶ M[J]}
    (hw : IsWeylConjugation p[J] l[J] p[J] l[J] w d₀)
    (hne : weylParameter l[J] d₀ (proj J) ≠ weylParameter l[J] (𝟙 _) (proj J))
    (hk : IsMaximalCompactSubgroup F G K)
    (hpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K)
    (hr : IsClosedSubgroup rho) (hμ : μ₁.IsHaarMeasure)
    (hY : ∀ α₀ ∈ simpleRelativeRoots i ν, 0 < RealTorusSpace.eval T α₀ (corootVector D α))
    (h : TruncationEstimate hG hi D J hK rho hs hc proj hρ hK₀ μM n e β c μ₁ A A' x (corootVector D α)) :
    let W := weylGram hG hi D J hK rho hs hc proj μM n e β c A A' x
    let P₀ := truncatedGram hG hi D J hρ hK₀ n e μ₁ x (corootVector D α) B B'
    ∃ (σ : Bool ≃ Fin (A.size J)) (σ' : Bool ≃ Fin (A'.size J)),
      (∀ b y, realWeylParameter l[J] (A.cw J (σ b)) (proj J) (er y).val = (er (lineAction b y)).val) ∧
      (∀ b y, realWeylParameter l[J] (A'.cw J (σ' b)) (proj J) (er y).val = (er (lineAction b y)).val) ∧
      SignedCompactDiagonal P₀ (fun b b' => W (σ b) (σ' b')) := by
  intro W P₀
  obtain ⟨σ, σ', hσ, hσ', he⟩ := TruncationEstimate.weyl hG hi hν D J hK rho hs hc proj
    hρ hK₀ μM n e β c μ₁ A A' x α hJ hα hp er her hx hw hne h
  refine ⟨σ, σ', hσ, hσ', compactDiagonal_of_weyl P₀ (fun b b' => W (σ b) (σ' b')) ?_ ?_ he⟩
  · intro L
    have hu := StandardExpansion.scattering hG hi hν D J hK rho hs hc proj A
    have hv := StandardExpansion.scattering hG hi hν D J hK rho hs hc proj A'
    have hx' := x.continuous_of_finiteDimensional
    filter_upwards [HasStandardScattering.intervalL2 hG hi hν D J hK rho hs hc proj hρ hK₀ μ₁ (e J)
      x (corootVector D α) hu hk hpos hr hμ hx' hY L,
      HasStandardScattering.intervalL2 hG hi hν D J hK rho hs hc proj hρ hK₀ μ₁ (e J)
      x (corootVector D α) hv hk hpos hr hμ hx' hY L] with R hR hR'
    exact hR.pairing hR'
  · exact fun b b' => weylGram_smooth hG hi D J hK rho hs hc proj μM n e β c A A' (σ b) (σ' b') x

end Langlands.KazhdanPatterson.RankTwoMoments
