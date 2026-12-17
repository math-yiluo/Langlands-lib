import Langlands.Covering.KazhdanPatterson.KPRankTwoBoundedTwistRestriction
import Langlands.Covering.KazhdanPatterson.KPRankTwoSharedScattering
import Langlands.Covering.KazhdanPatterson.KPRankTwoGramRegularity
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
local notation "Tw" => TwistedInducedForm hG hi J hK rho hs hc

/-- The untwisted convolutions have common finite coordinates, obtained from
one fixed set of samples by a fixed matrix. -/
def SampledTwistExpansion {I : Type*} (φ : I → H → ℂ) (f : C_c(H, ℂ)) : Prop :=
  ∃ (ω : I → H →* ℂˣ) (m : ℕ) (v : Fin m → H → ℂ) (x : Fin m → H) (a : Fin m → Fin m → ℂ)
      (b : I → Fin m → Λ → ℂ), (∀ i, IsAutomorphicTwist (ω i)) ∧ (∀ r, Tw (v r)) ∧
      (∀ i r lam, b i r lam = ∑ s, characterMultiple (ω i)⁻¹
        ((hK J).inducedConvolution lam f (φ i)) (x s) * a r s) ∧
      (∀ i r, IsMeromorphicInCoordinatesOn (b i r) univ) ∧
      ∀ i lam, (hK J).inducedConvolution lam f (φ i) =
        characterMultiple (ω i) (fun g => ∑ r, b i r lam * v r g)

variable (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (Standard.parabolicHom i ν J.roots))
  (L : ∀ S : ArthurTruncation.StandardIndex hG hi ν, LeviChart hG hi S hK)
  (hL : ChartL2 hG hi J hK rho hs hc (L J))
local notation "Vec" => weylVector hG hi D J hK rho hs hc proj er L hL
local notation "λₛ" => fun s : ℝ => imaginaryParameter F P[J] (er (fun _ => s)).val
local notation "μJ" => inducedL2Measure K (hK J).isCompact l[J] (L J).measure (L J).e (L J).β

private theorem scalar_line_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] (d : ℝ →ₗ[ℝ] X) (t : ℝ) : (t : ℂ) • d 1 = d t := by
  change algebraMap ℝ ℂ t • d 1 = d t
  rw [IsScalarTower.algebraMap_smul, ← map_smul, smul_eq_mul, mul_one]

include hν in
/-- One sign selects a common Weyl parameter for the family. The resulting
Weyl vectors have square-summable bounds at zero and for local differences. -/
theorem SampledTwistExpansion.weylVector_squareLocal
    (hk : IsMaximalCompactSubgroup F G K) (hr : IsClosedSubgroup rho)
    (hp : l[J] ≫ proj J = 𝟙 _) {I : Type*} {φ : I → H → ℂ} {f : C_c(H, ℂ)}
    (h : SampledTwistExpansion hG hi J hK rho hs hc φ f)
    (hb : LocalBessel (Measure.haar : Measure H) φ) {B : I → Λ → H → ℂ}
    (A : ∀ j, StandardExpansion hG hi D J hK rho hs hc proj (φ j) f (B j))
    (b : Bool) (σ : ∀ j, Fin ((A j).size J))
    (hσ : ∀ j y, realWeylParameter l[J] ((A j).cw J (σ j)) (proj J) (er y) =
        (er (lineAction b y)).val) :
    VectorSquareLocal (fun j => Vec (A j) (σ j)) := by
  cases isEmpty_or_nonempty I with
  | inl he => exact ⟨fun _ => 0, by simp, fun j => isEmptyElim j⟩
  | inr hn =>
    obtain ⟨j₀⟩ := hn
    obtain ⟨ω,m,v,x,a,d,hω,hv,hd,hm,hcvg⟩ := h
    have hw := (A j₀).hw J (σ j₀)
    obtain ⟨S⟩ := exists_sharedScattering hG hi hν D J hK rho hs hc proj hk hr hp hw hv
    have he (j) : weylParameter l[J] ((A j).cw J (σ j)) (proj J) =
        weylParameter l[J] ((A j₀).cw J (σ j₀)) (proj J) :=
      weylParameter_eq_of_line_eq ((Fam).standardPresentation (S₀)) hG hp er
        ((A j).hw J (σ j)) hw fun y => (hσ j y).trans (hσ j₀ y).symm
    let path := (imaginaryParameter F P[J]).comp ((L J).e.toLinearMap.comp (corootPath (L J).e er))
    have heq (s : ℝ) : path s = (λₛ) s := by
      simp only [path, LinearMap.comp_apply, LinearEquiv.coe_coe, corootPath_apply]
    have ha (r) (q : Fin (S.k r)) : ContDiff ℝ 1 (fun s => S.a r q ((λₛ) s)) := by
      simp_rw [← heq]
      exact smoothOnLine (S.ha r q) path (fun t => S.him r ⟨_, (heq t).symm⟩)
    have hd' (r) : SquareLocal (fun j t => d j r ((λₛ) t)) := by
      have ht := LocalBessel.sampledCoordinates (hK J) hb f (path 1) x (a r)
        (fun j g => ((ω j)⁻¹ g : ℂ)) (fun j => (hω j).inv.2.1)
      simp_rw [scalar_line_apply, heq] at ht
      simp_rw [hd, characterMultiple]
      exact ht
    refine squareLocal_of_twisted_sum p[J] l[J] μJ (ψ := S.ψ)
      (a := fun r q s => S.a r q ((λₛ) s)) (b := fun j r t => d j r ((λₛ) t))
      (fun r q => TwistedInducedForm.bounded hG hi J hK rho hs hc hL (S.hψ r q))
      ha hd' hω (fun j t => ?_)
    refine (weylVector_restriction hG hi D J hK rho hs hc proj er L hL (A j) (σ j) t).trans ?_
    exact Eventually.of_forall fun _ => SharedScattering.on_imaginary hG hi hν D J hK rho hs hc
      proj S (A j) hk hr hp hw (σ j) (he j) (hω j) (hm j) (hcvg j) _ _

end Langlands.KazhdanPatterson.RankTwoMoments
