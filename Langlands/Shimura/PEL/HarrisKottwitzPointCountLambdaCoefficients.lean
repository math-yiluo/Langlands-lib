import Langlands.Cohomology.EtaleFiniteness.StalkReduction
import Langlands.LinearAlgebra.ModuleScalarCokernel
import Langlands.Shimura.Coefficients.VaryingCoverScalarCokernel
import Langlands.Shimura.PEL.HarrisKottwitzPointCountCoefficients
import Langlands.Shimura.PEL.HarrisKottwitzPointCountLambdaCovers

/-! # Lisse single-place coefficient systems on the Harris point-count models -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard
open Langlands.Coefficients.AdicSystem Langlands.Cohomology
open Langlands.Cohomology.PowerReductionRefinement
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.LinearAlgebra.ModuleScalarCokernel
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.KottwitzPointCount Langlands.Shimura.KottwitzUnramified
open scoped Pointwise TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
variable {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable {C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)}
variable {p : ℕ} [Fact p.Prime]
variable {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat)

variable {P : Prerequisites.{0}} {h : Global.RationalProfiniteIntegerAdeleComparison}
variable {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
variable {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
variable (hRep : IntegralRepresentabilityStatement Dat P hAway compatibility)
variable (hEtale : IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility)
variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
variable (existence : RelativeDualSchemeExistenceStatement.{0})
variable (geometry : RelativeDualSchemeGeometryStatement.{0})
variable (hGen : GenericFibreComparisonStatement D C P dualityNaturality compatibility hAway Dat Kp)
variable (q : CMRepresentabilityStatement D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale)
variable (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h torsionFiniteEtale U.obj)

variable [Module.Finite ℚ A] {K : Type} [Field K] [NumberField K]
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable (U : SmallTameLevel D p)
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
variable (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove K ℓ.1)

variable (v : FinitePlacesAbove F (rationalPrimePlace p))

private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

section Reduction

variable {R : Type} [CommRing R] [IsLocalRing R]

local notation "𝔪" => IsLocalRing.maximalIdeal R

private theorem successorReductionSystem_isPowerCokernelSystem (V : ModuleCat.{0} R)
    {a : R} (ha : 𝔪 = Ideal.span {a}) :
    IsPowerCokernelSystem a (successorReductionSystem V) (fun n => n + 1) := by
  intro n m h
  let d := (successorReductionSystem V).map (homOfLE h).op
  let s := a ^ (n + 1) • 𝟙 ((successorReductionSystem V).obj (op m))
  have w : s ≫ d = 0 := by
    apply ModuleCat.hom_ext
    ext x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change (Submodule.Quotient.mk (a ^ (n + 1) • y) :
      V ⧸ (𝔪 ^ (n + 1) • ⊤ : Submodule R V)) = 0
    rw [Submodule.Quotient.mk_eq_zero, ha]
    exact (mem_principalPower_smul_top a (n + 1) _).mpr ⟨y, rfl⟩
  let S := ShortComplex.mk s d w
  have hS : S.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change (Submodule.Quotient.mk y : V ⧸ (𝔪 ^ (n + 1) • ⊤ : Submodule R V)) = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero, ha] at hx
    obtain ⟨z, hz⟩ := (mem_principalPower_smul_top a (n + 1) y).mp hx
    exact ⟨Submodule.Quotient.mk z, congrArg Submodule.Quotient.mk hz⟩
  let : Epi S.g := (ModuleCat.epi_iff_surjective d).mpr
    (transition_surjective 𝔪 (Nat.succ_le_succ h) V)
  exact ⟨w, ⟨hS.gIsCokernel⟩⟩

private def successorReductionValueIso (V : ModuleCat.{0} R)
    [Module.Free R V] [Module.Finite R V] {a : R} (ha : 𝔪 = Ideal.span {a}) (n : ℕ) :
    (successorReductionSystem V).obj (op n) ≅
      ModuleCat.of R (Fin (Module.finrank R V) → R ⧸ 𝔪 ^ (n + 1)) := by
  let t := a ^ (n + 1) • 𝟙 V
  have hr : LinearMap.range t.hom = (𝔪 ^ (n + 1) • ⊤ : Submodule R V) := by
    rw [ha]
    ext x
    exact (mem_principalPower_smul_top a (n + 1) x).symm
  exact ((ModuleCat.cokernelIsoRangeQuotient t) ≪≫ (Submodule.quotEquivOfEq _ _ hr).toModuleIso).symm
    ≪≫ basisCokernelIso (Module.finBasis R V) (a ^ (n + 1))
    ≪≫ (by rw [← Ideal.span_singleton_pow, ← ha])

private theorem lisseOfSuccessorReduction {X Z : Scheme.{0}} (f : Z ⟶ X)
    {G : ℕᵒᵖ ⥤ GrpCat.{0}} (Y : EquivariantDiagram G X.Etale)
    (hY : ∀ i, IsFiniteGeometricTorsor X (Y.action i))
    (M : EquivariantDiagram G (ModuleCat.{0} R)) (V : ModuleCat.{0} R)
    [Module.Free R V] [Module.Finite R V] {a : R} (ha : 𝔪 = Ideal.span {a})
    (e : M.obj ≅ successorReductionSystem V) :
    IsLisseReductionSystem (etaleAssociatedVaryingSystem X Y hY M ⋙ inverseImage f R) := by
  have hM := IsPowerCokernelSystem.ofIso e (successorReductionSystem_isPowerCokernelSystem V ha)
  have hY' := etaleAssociatedVaryingSystem_isPowerCokernelSystem X Y hY M hM
  have hZ := IsPowerCokernelSystem.map (inverseImage f R)
    (fun _ A => by rw [Functor.map_smul, (inverseImage f R).map_id A]) hY'
  refine ⟨?_, ?_⟩
  · intro n x
    have hv := (etaleAssociatedVaryingSystem_locallyConstant X Y hY M (op n)).ofValueIso
      (e.app (op n) ≪≫ successorReductionValueIso V ha n)
    obtain ⟨B, hx, eB⟩ := hv.inverseImage f x
    exact ⟨B, Module.finrank R V, hx, eB⟩
  · intro Ω _ _ x n
    simpa only [← ha] using stalkTransition_surjective_ker (Scheme.pointSmallEtale x) hZ n.le_succ

end Reduction

local notation "shift" => cmGeometricExponentShift 1
local notation "Oλ" => CoefficientIntegers lam.1
local notation "𝔪" => IsLocalRing.maximalIdeal Oλ
local notation "Λ" => cmHarrisTameLambdaLattice Kp U ρ ℓ lam
local notation "M" => cmHarrisTameLambdaLatticeAction Kp U ρ ℓ lam
local notation "congruenceGroups" => shift ⋙ torsionCongruenceGroups 𝔪 M
local notation "levels" => cmHarrisTameLambdaLevels Kp U ρ ℓ lam
local notation "repr" V:arg => cmIntegralRepresentation hRep V
local notation "lambdaModules" => cmHarrisPointCountLambdaModules Kp U ρ ℓ lam
local notation "lambdaCovers" => cmHarrisPointCountLambdaCovers Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam v
local notation "lambdaTorsors" => cmHarrisPointCountLambdaCovers_isFiniteGeometricTorsor
  Kp hRep hEtale dualityNaturality existence geometry hGen q hRigid U ρ ℓ lam v

omit [IsCMField F] [Module.Finite K W] in
private theorem placeAction_eq_tameLambdaAction (g : U.obj.subgroup) :
    ρ.placeAction ℓ.1 lam.1 (cmTameOrdinaryLevelHom Kp U g).1 = tameLambdaAction D ρ ℓ lam g.1 :=
  cmHarrisPlaceAction_awayHom ρ ℓ lam g.1

omit [IsCMField F] in
private theorem tameLambda_stable (g : U.obj.subgroup) (x : (Λ).carrier) :
    tameLambdaAction D ρ ℓ lam g.1 x.1 ∈ (Λ).carrier := by
  rw [← placeAction_eq_tameLambdaAction Kp U ρ ℓ lam g]
  exact (Λ).stable (cmTameOrdinaryLevelHom Kp U g) x.1 x.2

omit [IsCMField F] in
private theorem tameLambdaLatticeAction_asHom (g : U.obj.subgroup) :
    ((M).ρ g).asHom = ModuleCat.ofHom
      (latticeTransport D ρ ℓ lam (Λ).carrier g.1 1
        (fun x => by simpa using tameLambda_stable Kp U ρ ℓ lam g x)) := by
  apply ModuleCat.hom_ext
  ext x
  apply Subtype.ext
  change ρ.placeAction ℓ.1 lam.1 (cmTameOrdinaryLevelHom Kp U g).1 x.1 =
    1 • tameLambdaAction D ρ ℓ lam g.1 x.1
  rw [one_nsmul, placeAction_eq_tameLambdaAction]

/-- The point-count coefficient system for the actual stable lattice at `lam`.
The torsors use the normal tame congruence subgroup of each positive exponent. -/
def cmHarrisPointCountLambdaCoefficients :
    PointCountLevelCoefficients D v ρ ℓ lam (repr U) where
  lattice := (Λ).carrier
  isLattice := (Λ).isLattice
  stable := tameLambda_stable Kp U ρ ℓ lam
  refinements := shift ⋙ levels ⋙ ObjectProperty.ι _
  ref_le r := cmHarrisTameLambdaLevel_le Kp U ρ ℓ lam (r.unop + 1)
  ref_normal r := cmHarrisTameLambdaLevel_normal Kp U ρ ℓ lam (r.unop + 1)
  ref_transition := by intros; rfl
  ref_kernel r g := by
    change g.1 ∈ (cmHarrisTameLambdaLevel Kp U ρ ℓ lam (r.unop + 1)).obj.subgroup ↔ _
    rw [mem_cmHarrisTameLambdaLevel, ← tameLambdaLatticeAction_asHom]
    change (torsionAction 𝔪 M (r.unop + 1)).ρ g = 1 ↔
      ((torsionAction 𝔪 M (r.unop + 1)).ρ g).asHom = 𝟙 _
    exact ⟨congrArg End.asHom, End.ext⟩
  models r := repr (cmHarrisTameLambdaLevel Kp U ρ ℓ lam (r.unop + 1))
  groups := congruenceGroups
  quotient _ := QuotientGroup.mk' _
  quotient_surjective _ := QuotientGroup.mk'_surjective _
  quotient_kernel r := (QuotientGroup.ker_mk' _).trans
    (cmHarrisTameLambdaLevel_subgroupOf Kp U ρ ℓ lam (r.unop + 1)).symm
  quotient_transition _ _ := rfl
  covers := lambdaCovers
  torsors := lambdaTorsors
  modelIso := cmHarrisPointCountLambdaCoverModelIso Kp hRep hEtale dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam v
  model_over := cmHarrisPointCountLambdaCoverModelIso_over Kp hRep hEtale dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam v
  model_deck := cmHarrisPointCountLambdaCoverModelIso_deck Kp hRep hEtale dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam v
  model_transition := cmHarrisPointCountLambdaCoverModelIso_transition Kp hRep hEtale dualityNaturality
    existence geometry hGen q hRigid U ρ ℓ lam v
  modules := lambdaModules
  reduction := Iso.refl _
  reduction_action r g := by
    change (powerReduction 𝔪 (r.unop + 1)).map (((M).ρ g).asHom) ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp, tameLambdaLatticeAction_asHom]
  lisse := by
    obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_irreducible Oλ
    exact lisseOfSuccessorReduction _ lambdaCovers lambdaTorsors lambdaModules
      (ModuleCat.of Oλ (Λ).carrier)
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer a).mp ha) (Iso.refl _)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
