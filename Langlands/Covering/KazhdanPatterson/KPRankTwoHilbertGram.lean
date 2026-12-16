import Langlands.Covering.KazhdanPatterson.KPRankTwoPoleTail
import Langlands.Global.AdelicInducedL2Inner
import Langlands.Global.AdelicInducedRestrictionMemLp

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

private local instance (fam : StandardParabolicFamily F G) (S : Langlands.Global.StandardIndex F G fam.i fam.ν) :
    Mono (CommGroupScheme.groupHom (fam.f S)).hom.hom.left := (fam.standardPresentation S).mono_groupHom_f
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU
local notation "S₀" => familyIndex (Fam) J

/-- The chart realizes every square-integrable inducing vector in the weighted
space in which the Weyl pairings will be taken. -/
def ChartL2 (C : LeviChart hG hi J hK) : Prop :=
  (∀ y, 0 ≤ C.β y) ∧ ∀ φ, IsSquareIntegrableInducedForm K (hK J).isCompact rho hs hc p[J] u[J] l[J] φ →
    MemLp (inducedRestriction K p[J] l[J] φ) 2 (inducedL2Measure K (hK J).isCompact l[J] C.measure C.e C.β)

include hν in
theorem chartL2 (C : LeviChart hG hi J hK) (hβ : ∀ y, 0 ≤ C.β y)
    (hp : l[J] ≫ proj J = 𝟙 _) (hk : IsMaximalCompactSubgroup F G K) (hr : IsClosedSubgroup rho) :
    ChartL2 hG hi J hK rho hs hc C := by
  let : Fintype (relativeWeylGroup (Fam).i) := @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
  have := C.haar
  refine ⟨hβ, ?_⟩
  exact inducedRestrictionMemLp F G _ _ _ _ ((Fam).p S₀) ((Fam).iU S₀) ((Fam).l S₀) ((Fam).a S₀)
    ((Fam).standardPresentation S₀) ((Fam).isSplitTorus_splitComponent S₀) (Fam).isSplitTorus_torus
    (proj J) hG ((Fam).isUnipotentRadical S₀) ((Fam).isIso_subgroupMultiplication_levi_radical S₀)
    hp K (hK J) rho hs hc hk hr C.measure C.compat C.e C.β C.weight.1 C.weight.2.1 hβ

variable (L : ∀ S : ArthurTruncation.StandardIndex hG hi ν, LeviChart hG hi S hK)
  (Z : CentreChart (F := F) (i := i))
  (hL : ChartL2 hG hi J hK rho hs hc (L J))
  {v v' : AdelicGroupPoints F G → ℂ} {f f' : C_c(AdelicGroupPoints F G, ℂ)}
  {B B' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → AdelicGroupPoints F G → ℂ}
  (A : StandardExpansion hG hi D J hK rho hs hc proj v f B)
  (A' : StandardExpansion hG hi D J hK rho hs hc proj v' f' B')

set_option quotPrecheck false
local notation "μJ" => inducedL2Measure K (hK J).isCompact l[J] (L J).measure (L J).e (L J).β

/-- The finite expansion of a Weyl term at an imaginary parameter, realized
as a vector in the weighted Levi model. -/
def weylVector (t : Fin (A.size J)) (s : ℝ) : Lp ℂ 2 μJ :=
  let z := imaginaryParameter F P[J] (er (fun _ => s)).val
  ∑ j, A.a J t j z • (hL.2 _ (A.hψ J t j)).toLp _

local notation "Gram" => weylGram hG hi D J hK rho hs hc proj (fun S => (L S).measure) (fun S => (L S).n)
  (fun S => (L S).e) (fun S => (L S).β) Z.c
local notation "Vec" => weylVector hG hi D J hK rho hs hc proj er L hL

/-- The Gram coefficients have the second vector in the conjugate-linear slot. -/
theorem weylGram_inner (t : Fin (A.size J)) (t' : Fin (A'.size J)) (a b : ℝ) :
    Gram A A' (corootPath (L J).e er) t t' a b =
      (corootCovolume hG hi ν D J (L J).e Z.c : ℂ) * ⟪Vec A' t' b, Vec A t a⟫_ℂ := by
  have := (L J).haar
  have he (j k) : ⟪(hL.2 _ (A'.hψ J t' k)).toLp _, (hL.2 _ (A.hψ J t j)).toLp _⟫_ℂ =
      inducedInnerProduct K (hK J).isCompact p[J] l[J] (L J).measure (L J).e (L J).β
        (A.ψ J t j) (A'.ψ J t' k) :=
    inner_eq_inducedInnerProduct K (hK J).isCompact p[J] l[J] (L J).measure (L J).e (L J).β
      (L J).weight.1 hL.1 _ _ _ _ (hL.2 _ (A'.hψ J t' k)).coeFn_toLp (hL.2 _ (A.hψ J t j)).coeFn_toLp
  unfold weylGram weylVector
  simp only [corootPath_apply, inner_sum, inner_smul_right, sum_inner, inner_smul_left, he,
    Finset.mul_sum, mul_assoc]

/-- The prescribed sign of the action on the line fixes each index uniquely. -/
theorem weylIndex_unique (σ τ : Bool ≃ Fin (A.size J))
    (hσ : ∀ b y, realWeylParameter l[J] (A.cw J (σ b)) (proj J) (er y).val = (er (lineAction b y)).val)
    (hτ : ∀ b y, realWeylParameter l[J] (A.cw J (τ b)) (proj J) (er y).val = (er (lineAction b y)).val) :
    σ = τ := by
  apply Equiv.ext
  intro b
  obtain ⟨b', hb⟩ := τ.surjective (σ b)
  have hv := hτ b' (fun _ => 1)
  rw [hb, hσ] at hv
  have he := congrFun (er.injective (Subtype.ext hv)) 0
  have hbb : b' = b := by
    cases b <;> cases b'
    · rfl
    · norm_num [lineAction] at he
    · norm_num [lineAction] at he
    · rfl
  exact (hb.symm.trans (congrArg τ hbb))

private theorem norm_gram_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ℂ) (x y : E) : 2 * ‖c * ⟪y, x⟫_ℂ‖ ≤ ‖c * ⟪x, x⟫_ℂ‖ + ‖c * ⟪y, y⟫_ℂ‖ := by
  simp only [norm_mul, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  rw [← mul_add, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  nlinarith [norm_inner_le_norm y x (𝕜 := ℂ), sq_nonneg (‖x‖ - ‖y‖)]

include hL in
/-- Cauchy–Schwarz with the same coroot factor in all three terms. -/
theorem weylGram_bound (t : Fin (A.size J)) (t' : Fin (A'.size J)) (a b : ℝ) :
    2 * ‖Gram A A' (corootPath (L J).e er) t t' a b‖ ≤
      ‖Gram A A (corootPath (L J).e er) t t a a‖ + ‖Gram A' A' (corootPath (L J).e er) t' t' b b‖ := by
  simp only [weylGram_inner hG hi D J hK rho hs hc proj er L Z hL]
  exact norm_gram_le _ _ _

end Langlands.KazhdanPatterson.RankTwoMoments
