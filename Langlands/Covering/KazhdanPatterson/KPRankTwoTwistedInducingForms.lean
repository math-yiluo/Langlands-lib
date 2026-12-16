import Langlands.Covering.KazhdanPatterson.KPRankTwoCharacterTransfer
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
open Langlands.Global.InducedInnerProductIntegrable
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
private local instance (fam : StandardParabolicFamily F G) (S : Langlands.Global.StandardIndex F G fam.i fam.ν) :
    Mono (CommGroupScheme.groupHom (fam.f S)).hom.hom.left := (fam.standardPresentation S).mono_groupHom_f
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU
local notation "S₀" => familyIndex (Fam) J

set_option quotPrecheck false
local notation "Sq" => IsSquareIntegrableInducedForm K (hK J).isCompact rho hs hc p[J] u[J] l[J]
local notation "Reg" => IsStandardRegularParameter (ν := ν) D J.roots

/-- Functions obtained by multiplying square-integrable induced forms by
unitary automorphic characters. -/
def TwistedInducedForm (v : H → ℂ) : Prop :=
  ∃ (ω : H →* ℂˣ) (u : H → ℂ), IsAutomorphicTwist ω ∧ Sq u ∧ v = characterMultiple ω u

local notation "Tw" => TwistedInducedForm hG hi J hK rho hs hc

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem IsAutomorphicTwist.inv {ω : H →* ℂˣ} (h : IsAutomorphicTwist ω) :
    IsAutomorphicTwist ω⁻¹ := by
  refine ⟨?_, fun g => ?_, fun g => ?_, fun {V} hV j u => ?_⟩
  · simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    exact h.1.inv₀ fun g => (ω g).ne_zero
  · rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv, h.2.1, inv_one]
  · rw [MonoidHom.inv_apply, h.2.2.1, inv_one]
  · rw [MonoidHom.inv_apply, h.2.2.2 hV, inv_one]

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem characterMultiple_inv {ω : H →* ℂˣ} (v : H → ℂ) :
    characterMultiple ω⁻¹ (characterMultiple ω v) = v := by
  funext g
  simp only [characterMultiple, MonoidHom.inv_apply, ← mul_assoc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_mul]

theorem TwistedInducedForm.continuous {v : H → ℂ} (h : Tw v) : Continuous v := by
  obtain ⟨ω,u,hω,hu,rfl⟩ := h
  exact hω.1.mul hu.1.2.1.1

theorem StandardExpansion.convolution_sq {v : H → ℂ} {f : C_c(H, ℂ)} {B : Λ → H → ℂ}
    (A : StandardExpansion hG hi D J hK rho hs hc proj v f B) (lam : Λ) :
    Sq ((hK J).inducedConvolution lam f v) := by
  let S := squareIntegrableInducedForms p[J] l[J] (hK J).isCompact rho hs hc u[J]
  rw [A.hconv]
  have he : (fun g => ∑ j, A.b j lam * A.vec j g) = ∑ j, A.b j lam • A.vec j := by
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  exact S.sum_mem fun j _ => S.smul_mem _ (A.hvec j)

/-- Each convolved vector with the initial twist removed is a possible
fixed input for a new scattering expansion. -/
theorem StandardExpansion.twisted_input {ω : H →* ℂˣ} (hω : IsAutomorphicTwist ω)
    {v : H → ℂ} {f : C_c(H, ℂ)} {B : Λ → H → ℂ}
    (A : StandardExpansion hG hi D J hK rho hs hc proj (characterMultiple ω v) f B)
    (lam : Λ) : Tw ((hK J).inducedConvolution lam (hω.test f) v) := by
  refine ⟨ω⁻¹, _, hω.inv, StandardExpansion.convolution_sq hG hi D J hK rho hs hc proj A lam, ?_⟩
  rw [hω.convolution, characterMultiple_inv]

local notation "W" => (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
local notation "jU" => (u[J] ≫ p[J])
local notation "dm" w => intertwiningMeasure F p[J] u[J] (u[J] ≫ p[J]) (innerAdelicPoint F G w)

include hν in
/-- A fixed twisted input has a convergent intertwining integral far in the
positive chamber and a finite expansion holomorphic at imaginary parameters. -/
theorem TwistedInducedForm.scattering (hk : IsMaximalCompactSubgroup F G K)
    (hr : IsClosedSubgroup rho) (hp : l[J] ≫ proj J = 𝟙 _)
    {w : W} {c : M[J] ⟶ M[J]} (hw : IsWeylConjugation p[J] l[J] p[J] l[J] w c)
    {v : H → ℂ} (hv : Tw v) :
    ∃ (k : ℕ) (ψ : Fin k → H → ℂ) (a : Fin k → Λ → ℂ) (U : Set Λ),
      (∀ i, Tw (ψ i)) ∧ range (imaginaryParameter F P[J]) ⊆ U ∧
      (∀ i, IsMeromorphicInCoordinatesOn (a i) U) ∧
      ∃ R : ℝ, ∀ lam, Reg R lam → ∀ g,
        Integrable ((hK J).intertwiningIntegrand u[J] (jU) w v lam g) (dm w) ∧
        (hK J).intertwiningOperator (hK J) u[J] l[J] u[J] c (proj J) w v lam g =
          ∑ i, a i lam * ψ i g := by
  let fam := Fam
  let I := S₀
  let : Fintype (relativeWeylGroup fam.i) := @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
  have hU := fam.isUnipotentRadical I
  obtain ⟨ω,u,hω,hu,rfl⟩ := hv
  obtain ⟨k,ψ,a,U,hψ,hiU,ha,R,hR⟩ := intertwiningSquareIntegrableExpansion F G _ _ _ _ _ _ _ _
    (fam.p I) (fam.iU I) (fam.l I) (fam.a I) (fam.standardPresentation I)
    (fam.isSplitTorus_splitComponent I) fam.isSplitTorus_torus (fam.p I) (fam.iU I) (fam.l I)
    (fam.a I) (fam.standardPresentation I) (proj J) w c hG hU hU
    (fam.isIso_subgroupMultiplication_levi_radical I) hp hw K (hK J) (hK J) rho hs hc u hk hr hu
  obtain ⟨T,hT⟩ := intertwiningIntegrability F G _ _ _ _ _ _ _ (fam.p I) (fam.iU I)
    (fam.l I) (fam.a I) (fam.standardPresentation I) (fam.isSplitTorus_splitComponent I)
    fam.isSplitTorus_torus (fam.p I) (fam.iU I) (fam.l I) w c hG hU
    (fam.isCompatible I).parabolic hU (fam.isCompatible I).levi
    (fam.isIso_subgroupMultiplication_levi_radical I) hw K (hK J) rho hs hc u hk hr hu.1
  obtain ⟨R',hR'⟩ := standardThreshold hG hi hν D J (max R T)
  refine ⟨k, fun i => characterMultiple ω (ψ i), a, U,
    fun i => ⟨ω,ψ i,hω,hψ i,rfl⟩, hiU, ha, R', fun lam hlam g => ?_⟩
  have hs' := hR' lam hlam
  constructor
  · have hint := hT lam (fun b hb => (le_max_right _ _).trans_lt (hs' b hb)) g
    refine (hint.const_mul (ω g : ℂ)).congr (Eventually.of_forall fun x => ?_)
    let y := (Quotient.out x : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (jU)))
    obtain ⟨z,hz⟩ : ∃ z, map F _ G (jU) z = y.val := y.property
    have hu₀ : IsUnipotent (Standard.unipotentScheme i ν J.roots) := hU.1.isUnipotent
    have he : ω ((innerAdelicPoint F G w)⁻¹ * y.val * g) = ω g := by
      rw [map_mul, map_mul, ← hz, hω.2.2.2 hu₀, map_inv,
        innerAdelicPoint_eq_rational, hω.2.2.1, inv_one, one_mul, one_mul]
    unfold IsIwasawaCompact.intertwiningIntegrand IsIwasawaCompact.parameterTwist characterMultiple
    rw [he, mul_assoc]
  · have hs₀ := hR lam (fun b hb => (le_max_left _ _).trans_lt (hs' b hb)) g
    have hs₁ : IsClosedImmersion (fam.iU I ≫ p[J]).hom.hom.left := fam.closedU I
    rw [hω.intertwining (hK J) u[J] hU.1.isUnipotent]
    refine (congrArg (fun r : ℂ => (ω g : ℂ) * r) hs₀).trans ?_
    simp only [characterMultiple, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Langlands.KazhdanPatterson.RankTwoMoments
