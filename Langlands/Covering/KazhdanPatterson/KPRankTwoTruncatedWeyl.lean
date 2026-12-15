import Langlands.Covering.KazhdanPatterson.KPRankTwoTruncationEstimate
import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylIndices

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
  (x : ℝ → Fin (n J) → ℝ) (Y : V T)

local notation "X₁" => (Fin 1 → ℝ)
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

/-- The paired finite Gram matrix coefficient at a pair of Weyl indices, with the
coroot covolume included. -/
def weylGram (t : Fin (A.size J)) (t' : Fin (A'.size J)) (a b : ℝ) : ℂ :=
  let z := fun s => imaginaryParameter F P[J] (e J (x s))
  (corootCovolume hG hi ν D J (e J) c : ℂ) *
    ∑ j, ∑ k, A.a J t j (z a) * (starRingEnd ℂ) (A'.a J t' k (z b)) *
      inducedInnerProduct K (hK J).isCompact p[J] l[J] (μM J) (e J) (β J) (A.ψ J t j) (A'.ψ J t' k)

/-- The norm-one truncated pairing on two spectral coordinates. -/
def truncatedGram (E E' : Λ → H → ℂ) (R a b : ℝ) : ℂ :=
  let μQ := LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
    (isDiscrete_rationalNormOneSubgroup F G) μ₁
  ∫ q, truncatedPath hG hi D J hρ hK₀ (e J) x Y E R a q *
    (starRingEnd ℂ) (truncatedPath hG hi D J hρ hK₀ (e J) x Y E' R b q) ∂μQ

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

include hν in
/-- The compact-square estimate along the positive coroot ray has two paired quotients.
The same two index equivalences work for every square and every truncation radius. -/
theorem TruncationEstimate.weyl (α : characterLattice T) (hJ : J.roots = ∅)
    (hα : simpleFinset ν hG hi \ J.1 = {α})
    (hp : ∀ S, l[S] ≫ proj S = 𝟙 _)
    (er : X₁ ≃ₗ[ℝ] relativeParameterSpace (F := F) p[J])
    (her : ∀ y, realParameterPairing F P[J] (er y).val
      (toCharacterDual F i ν J.roots (corootVector D α)) = y 0)
    (hx : ∀ a, e J (x a) = (er (fun _ => a)).val)
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {d₀ : M[J] ⟶ M[J]}
    (hw : IsWeylConjugation p[J] l[J] p[J] l[J] w d₀)
    (hne : weylParameter l[J] d₀ (proj J) ≠ weylParameter l[J] (𝟙 _) (proj J))
    (h : TruncationEstimate hG hi D J hK rho hs hc proj hρ hK₀ μM n e β c μ₁ A A' x (corootVector D α)) :
    let W := weylGram hG hi D J hK rho hs hc proj μM n e β c A A' x
    let P₀ := truncatedGram hG hi D J hρ hK₀ n e μ₁ x (corootVector D α) B B'
    ∃ (σ : Bool ≃ Fin (A.size J)) (σ' : Bool ≃ Fin (A'.size J)),
      (∀ b y, realWeylParameter l[J] (A.cw J (σ b)) (proj J) (er y).val = (er (lineAction b y)).val) ∧
      (∀ b y, realWeylParameter l[J] (A'.cw J (σ' b)) (proj J) (er y).val = (er (lineAction b y)).val) ∧
      ∀ L : ℝ, ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop,
        WeylEstimate L R (C * Real.exp (-(δ * R))) (P₀ R)
          (W (σ false) (σ' false)) (W (σ true) (σ' true))
          (W (σ false) (σ' true)) (W (σ true) (σ' false)) := by
  intro W P₀
  let pres := (Fam).standardPresentation (familyIndex (Fam) J)
  obtain ⟨σ, hσ⟩ := exists_signIndex pres hG (hp J) er hw hne (A.hw J) (A.hinj J) (A.hsur J)
  obtain ⟨σ', hσ'⟩ := exists_signIndex pres hG (hp J) er hw hne (A'.hw J) (A'.hinj J) (A'.hsur J)
  refine ⟨σ, σ', hσ, hσ', fun L => ?_⟩
  obtain ⟨δ, C, hδ, he⟩ := h L
  refine ⟨δ, C, hδ, ?_⟩
  filter_upwards [he] with R hR
  let Y := corootVector D α
  let z := fun t => imaginaryParameter F P[J] (e J (x t))
  let freq := fun (S : AI) (t : Fin (A.size S)) (t' : Fin (A'.size S)) (a b : ℝ) => weylParameter l[J] (A.cw S t) (proj S) (z a) +
    weylParameter l[J] (A'.cw S t') (proj S) (parameterConj F _ (z b))
  let denom := fun (S : AI) (t : Fin (A.size S)) (t' : Fin (A'.size S)) (a b : ℝ) => ∏ α ∈ simpleFinset ν hG hi \ S.1,
    complexParameterPairing F _ (freq S t t' a b) (toCharacterDual F i ν S.roots (corootVector D α))
  let Z := fun (S : AI) (t : Fin (A.size S)) (t' : Fin (A'.size S)) (a b : ℝ) =>
    complexParameterPairing F _ (freq S t t' a b) (toCharacterDual F i ν S.roots (R • Y))
  let coeff := fun (S : AI) (t : Fin (A.size S)) (t' : Fin (A'.size S)) (a b : ℝ) =>
    ∑ j, ∑ k, A.a S t j (z a) * (starRingEnd ℂ) (A'.a S t' k (z b)) *
      inducedInnerProduct K (hK S).isCompact p[S] l[S] (μM S) (e S) (β S) (A.ψ S t j) (A'.ψ S t' k)
  have hfreq (b b' : Bool) (s t : ℝ) :
      complexParameterPairing F _ (freq J (σ b) (σ' b') s t) (toCharacterDual F i ν J.roots Y) =
        signedDenom b b' s t := by
    unfold freq z
    rw [hx, hx]
    exact signed_frequency er (hσ b) (hσ' b') _ her (fun _ => s) (fun _ => t)
  refine weylEstimate_of_sum (U := fun S => Fin (A.size S)) (V := fun S => Fin (A'.size S)) J σ σ'
    (fun S t => minimal_weyl_target hG hi hν J S hJ (hp S) (A.hw S t))
    (fun S => (corootCovolume hG hi ν D S (e S) c : ℂ)) Z denom coeff L R _ (P₀ R) ?_ ?_ hR
  · intro b b' s t
    unfold denom
    rw [hα, Finset.prod_singleton]
    exact hfreq b b' s t
  · intro b b' s t
    unfold Z
    rw [map_smul, map_smul, hfreq, Complex.real_smul]

end Langlands.KazhdanPatterson.RankTwoMoments
