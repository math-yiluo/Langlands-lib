import Langlands.Shimura.PEL.HarrisTaylorCMNormalReverseTransport
import Langlands.Shimura.PEL.HarrisTaylorCMScaledLambdaComparison
import Langlands.Geometry.EtaleInverseImageTrivialFactors

/-! # Reverse coefficient maps on the geometric CM levels -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open EtaleInverseImage EtaleGeometricDiagram

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

section Arrows

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A]

/-- The inverse right translation by an element `g` of a level `U`, as an endomorphism of `U`. -/
def smallCMSelfInverseArrow (U : SmallCMLevel D) (g : U.obj.subgroup) : U ⟶ U :=
  haveI : (U.obj.subgroup.subgroupOf U.obj.subgroup).Normal := by
    rw [Subgroup.subgroupOf_self]
    infer_instance
  smallCMNormalInverseArrow D U U le_rfl g

@[simp] theorem smallCMSelfInverseArrow_element (U : SmallCMLevel D) (g : U.obj.subgroup) :
    (smallCMSelfInverseArrow D U g).hom.element =
      (g : D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ)⁻¹ := rfl

theorem smallCMSelfInverseArrow_mem (U : SmallCMLevel D) (g : U.obj.subgroup) :
    (smallCMSelfInverseArrow D U g).hom.element ∈ U.obj.subgroup := by
  rw [smallCMSelfInverseArrow_element]
  exact U.obj.subgroup.inv_mem g.2

/-- For `V` normal in `U` and `g ∈ U`, the inverse right translation by `g` on `V`, followed by
the inclusion `V ≤ U`, is the inclusion followed by the inverse right translation by `g` on `U`. -/
theorem smallCMNormalInverseArrow_comp_inclusion (U V : SmallCMLevel D)
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
    (g : U.obj.subgroup) :
    smallCMNormalInverseArrow D U V hVU g ≫ smallCMInclusion D hVU =
      smallCMInclusion D hVU ≫ smallCMSelfInverseArrow D U g := by
  apply ObjectProperty.hom_ext
  apply Langlands.Shimura.CompactOpenLevel.Arrow.ext
  change (smallCMNormalInverseArrow D U V hVU g).hom.element *
      (smallCMInclusion D hVU).hom.element =
    (smallCMInclusion D hVU).hom.element * (smallCMSelfInverseArrow D U g).hom.element
  have h1 : (smallCMInclusion D hVU).hom.element = 1 := by
    have := smallCMArrowElement_inclusion D hVU
    change (MulOpposite.unop (smallCMInclusion D hVU).hom.element)⁻¹ = 1 at this
    rw [inv_eq_one] at this
    exact MulOpposite.unop_injective this
  rw [h1, mul_one, one_mul]
  rfl

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)

/-- An admissible exponent of the inclusion `V ≤ U` is admissible for the inverse right
translation on `V` by any `g ∈ U`, when `V` is normal in `U`. -/
theorem cmHarrisLatticeScaled_normalInverseArrow (U V : SmallCMLevel D)
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
    (e : ℕ) (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e)
    (g : U.obj.subgroup) :
    CMHarrisLatticeScaled D ρ p (smallCMNormalInverseArrow D U V hVU g) e := by
  have hc := CMHarrisLatticeScaled.comp D ρ p he
    (cmHarrisLatticeScaled_zero_of_mem D ρ p (smallCMSelfInverseArrow D U g)
      (smallCMSelfInverseArrow_mem D U g))
  rw [← smallCMNormalInverseArrow_comp_inclusion, Nat.zero_add] at hc
  intro x hx
  have := hc x (harrisLattice_mono ρ p _ _ (CompactOpenLevel.inverseOpposite_mono hVU) hx)
  rwa [smallCMArrowElement_comp, smallCMArrowElement_inclusion, mul_one] at this

/-- The morphism `⟨V, 0⟩ ⟶ ⟨V, e⟩` of scaled levels given by the inverse right translation by
`g ∈ U` on a normal subgroup `V` of `U`, for an admissible exponent `e` of the inclusion. -/
def cmScaledNormalInverseArrow (U V : SmallCMLevel D)
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
    (e : ℕ) (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e)
    (g : U.obj.subgroup) :
    (⟨V, 0⟩ : CMScaledLevel D ρ p) ⟶ ⟨V, e⟩ :=
  ⟨smallCMNormalInverseArrow D U V hVU g, Nat.zero_le e, by
    rw [Nat.sub_zero]
    exact cmHarrisLatticeScaled_normalInverseArrow D ρ p U V hVU e he g⟩

/-- The morphism `⟨U, s⟩ ⟶ ⟨U, s⟩` of scaled levels given by the inverse right translation by
`g ∈ U`. -/
def cmScaledSelfInverseArrow (U : SmallCMLevel D) (s : ℕ) (g : U.obj.subgroup) :
    (⟨U, s⟩ : CMScaledLevel D ρ p) ⟶ ⟨U, s⟩ :=
  ⟨smallCMSelfInverseArrow D U g, le_rfl, by
    rw [Nat.sub_self]
    exact cmHarrisLatticeScaled_zero_of_mem D ρ p _ (smallCMSelfInverseArrow_mem D U g)⟩

/-- The two factorizations of the inverse right translation by `g` followed by the inclusion. -/
theorem cmScaledNormalInverseArrow_comp_inclusion (U V : SmallCMLevel D)
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
    (e : ℕ) (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e)
    (g : U.obj.subgroup) :
    CMScaledLevel.raise D ρ p V (Nat.zero_le e) ≫ cmScaledInclusion D ρ p hVU e e he ≫
        cmScaledSelfInverseArrow D ρ p U (e + e) g =
      cmScaledNormalInverseArrow D ρ p U V hVU e he g ≫ cmScaledInclusion D ρ p hVU e e he := by
  apply CMScaledLevel.Hom.ext
  change 𝟙 V ≫ smallCMInclusion D hVU ≫ smallCMSelfInverseArrow D U g =
    smallCMNormalInverseArrow D U V hVU g ≫ smallCMInclusion D hVU
  rw [Category.id_comp, smallCMNormalInverseArrow_comp_inclusion]

end Arrows

variable {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

local notation "Galois" => (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
local notation "schemes" => cmSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "geometricSchemes" => cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "projection" => cmGeometricProjection D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "galoisMap" => cmGeometricGaloisMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K] (p : Global.FinitePlace ℚ)
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "Rcoeff" => HarrisCoefficientIntegers K p

variable (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "ℓ" => harrisCoefficientPrime p
local notation "hℓ" => harrisCoefficientPrime_ne_zero p
local notation "system" U:max => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p ℓ hℓ existence geometry
  (hRigid U)
local notation "transportMap" => cmHarrisTransportSheafMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid p ρ
local notation "geometricGaloisSchemes" => cmScaledGeometricGaloisSchemes D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ
local notation "galoisProjection" => cmScaledGeometricGaloisProjection D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ
local notation "galoisCoefficients" => cmHarrisScaledGeometricGaloisCoefficientDiagram D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q p ρ existence
  geometry hRigid
local notation "reverseMap" => cmHarrisReverseSheafMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid p ρ
local notation "inclusionArrow" hVU:max s:max e:max he:max k:max =>
  cmScaledGaloisArrow D p ρ (cmScaledInclusion D ρ p hVU s e he) (𝟙 (op k)) (1 : Galois)

/-! ## The geometric reverse map -/

/-- The reverse coefficient map on the geometric level of `V`: for the inclusion `V ≤ U` with
exponent `e`, the inverse image along the geometric projection of the reverse transport map
`cmHarrisReverseSheafMap`, followed by the inverse of the square comparison of inverse images. -/
def cmHarrisGeometricReverseMap {V U : SmallCMLevel D} (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (s e : ℕ) (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e) (k : ℕ)
    [Etale ((schemes).map (smallCMInclusion D hVU))] :
    (galoisCoefficients).obj ((op (⟨V, s⟩ : CMScaledLevel D ρ p), op k), SingleObj.star Galois) ⟶
      (inverseImage ((geometricGaloisSchemes).map (inclusionArrow hVU s e he k)).unop
          Rcoeff).obj
        ((galoisCoefficients).obj ((op (⟨U, s + e⟩ : CMScaledLevel D ρ p), op k),
          SingleObj.star Galois)) :=
  (inverseImage ((projection).app V) Rcoeff).map
      (reverseMap hVU s e he k ((schemes).map (smallCMInclusion D hVU)) rfl ≫
        (inverseImageIsoRestriction ((schemes).map (smallCMInclusion D hVU)) Rcoeff).inv.app
          ((system U).obj (op k))) ≫
    (squareInverseImageIso Rcoeff ((projection).app U) ((projection).app V)
      ((schemes).map (smallCMInclusion D hVU))
      ((geometricGaloisSchemes).map (inclusionArrow hVU s e he k)).unop
      (diagramProjection_square (galoisProjection) (inclusionArrow hVU s e he k))
      ((system U).obj (op k))).inv

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- Conjugating maps `f`, `g` with `f ≫ g = c` by an isomorphism `S : Z ≅ G X` after applying an
additive functor `G` gives maps whose composite is `c`. -/
theorem conj_map_comp_map_conj {𝒞 𝒟 : Type*} [Category 𝒞] [Preadditive 𝒞] [Category 𝒟]
    [Preadditive 𝒟] (G : 𝒞 ⥤ 𝒟) [G.Additive] {X Y : 𝒞} {Z : 𝒟} (S : Z ≅ G.obj X)
    (f : X ⟶ Y) (g : Y ⟶ X) (c : ℕ) (hfg : f ≫ g = c • 𝟙 X) :
    (S.hom ≫ G.map f) ≫ (G.map g ≫ S.inv) = c • 𝟙 Z := by
  rw [Category.assoc, ← G.map_comp_assoc, hfg, CategoryTheory.Functor.map_nsmul,
    CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Category.id_comp,
    Preadditive.comp_nsmul, Iso.hom_inv_id]

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- The reverse composite of `conj_map_comp_map_conj`. -/
theorem map_conj_comp_conj_map {𝒞 𝒟 : Type*} [Category 𝒞] [Preadditive 𝒞] [Category 𝒟]
    [Preadditive 𝒟] (G : 𝒞 ⥤ 𝒟) [G.Additive] {X Y : 𝒞} {Z : 𝒟} (S : Z ≅ G.obj X)
    (f : X ⟶ Y) (g : Y ⟶ X) (c : ℕ) (hgf : g ≫ f = c • 𝟙 Y) :
    (G.map g ≫ S.inv) ≫ (S.hom ≫ G.map f) = c • 𝟙 (G.obj Y) := by
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← G.map_comp, hgf, CategoryTheory.Functor.map_nsmul,
    CategoryTheory.Functor.map_id]

/-- The coefficient map of the inclusion with exponent `e`, followed by the geometric reverse
map, is `ℓ ^ e`. -/
theorem cmHarrisScaledGeometricGaloisCoefficientDiagram_map_reverse {V U : SmallCMLevel D}
    (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (s e : ℕ) (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e) (k : ℕ)
    [Etale ((schemes).map (smallCMInclusion D hVU))] :
    (galoisCoefficients).map (inclusionArrow hVU s e he k) ≫
        cmHarrisGeometricReverseMap D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q p ρ existence geometry hRigid hVU s e he
          k = (ℓ ^ e) • 𝟙 _ := by
  rw [cmHarrisScaledGeometricGaloisCoefficientDiagram_map_eq D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry
    hRigid (inclusionArrow hVU s e he k)
    (hE := (inferInstance : Etale ((schemes).map (smallCMInclusion D hVU))))]
  have hT := cmHarrisTransportSheafMap_reverse D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q existence geometry hRigid p ρ hVU s e he k
    ((schemes).map (smallCMInclusion D hVU)) rfl
  refine conj_map_comp_map_conj (inverseImage ((projection).app V) Rcoeff)
    (squareInverseImageIso Rcoeff ((projection).app U) ((projection).app V)
      ((schemes).map (smallCMInclusion D hVU))
      ((geometricGaloisSchemes).map (inclusionArrow hVU s e he k)).unop
      (diagramProjection_square (galoisProjection) (inclusionArrow hVU s e he k))
      ((system U).obj (op k)))
    ((inverseImageIsoRestriction ((schemes).map (smallCMInclusion D hVU)) Rcoeff).hom.app
        ((system U).obj (op k)) ≫
      transportMap (cmScaledInclusion D ρ p hVU s e he) (le_refl k)
        ((schemes).map (smallCMInclusion D hVU)) rfl)
    (reverseMap hVU s e he k ((schemes).map (smallCMInclusion D hVU)) rfl ≫
      (inverseImageIsoRestriction ((schemes).map (smallCMInclusion D hVU)) Rcoeff).inv.app
        ((system U).obj (op k))) (ℓ ^ e) ?_
  rw [Category.assoc, reassoc_of% hT, Preadditive.nsmul_comp, Category.id_comp,
    Preadditive.comp_nsmul, Iso.hom_inv_id_app]

/-- The geometric reverse map followed by the coefficient map of the inclusion with exponent `e`
is `ℓ ^ e`. -/
theorem cmHarrisGeometricReverseMap_map {V U : SmallCMLevel D}
    (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (s e : ℕ) (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e) (k : ℕ)
    [Etale ((schemes).map (smallCMInclusion D hVU))] :
    cmHarrisGeometricReverseMap D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q p ρ existence geometry hRigid hVU s e he
          k ≫ (galoisCoefficients).map (inclusionArrow hVU s e he k) = (ℓ ^ e) • 𝟙 _ := by
  rw [cmHarrisScaledGeometricGaloisCoefficientDiagram_map_eq D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry
    hRigid (inclusionArrow hVU s e he k)
    (hE := (inferInstance : Etale ((schemes).map (smallCMInclusion D hVU))))]
  have hT := cmHarrisReverseSheafMap_transport D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q existence geometry hRigid p ρ hVU s e he k
    ((schemes).map (smallCMInclusion D hVU)) rfl
  refine map_conj_comp_conj_map (inverseImage ((projection).app V) Rcoeff) _
    ((inverseImageIsoRestriction ((schemes).map (smallCMInclusion D hVU)) Rcoeff).hom.app
        ((system U).obj (op k)) ≫
      transportMap (cmScaledInclusion D ρ p hVU s e he) (le_refl k)
        ((schemes).map (smallCMInclusion D hVU)) rfl) _ (ℓ ^ e) ?_
  rw [Category.assoc, Iso.inv_hom_id_app_assoc, hT]
  rfl

/-! ## The deck transformations of the inclusion -/

local notation "normalArrow" U:max V:max hVU:max e:max he:max g:max k:max =>
  cmScaledGaloisArrow D p ρ (cmScaledNormalInverseArrow D ρ p U V hVU e he g) (𝟙 (op k))
    (1 : Galois)
local notation "selfArrow" U:max s:max g:max k:max =>
  cmScaledGaloisArrow D p ρ (cmScaledSelfInverseArrow D ρ p U s g) (𝟙 (op k)) (1 : Galois)
local notation "raiseArrow" V:max e:max k:max =>
  cmScaledGaloisArrow D p ρ (CMScaledLevel.raise D ρ p V (Nat.zero_le e)) (𝟙 (op k))
    (1 : Galois)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The two factorizations of `cmScaledNormalInverseArrow_comp_inclusion` in the index category
of scaled levels, stages and Galois elements. -/
theorem cmScaledGaloisArrow_normal_comp_inclusion (U V : SmallCMLevel D)
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
    (e : ℕ) (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e) (g : U.obj.subgroup)
    (k : ℕ) :
    selfArrow U (e + e) g k ≫ (inclusionArrow hVU e e he k ≫ raiseArrow V e k) =
      inclusionArrow hVU e e he k ≫ normalArrow U V hVU e he g k := by
  apply CategoryTheory.Prod.hom_ext
  · apply CategoryTheory.Prod.hom_ext
    · exact congrArg Quiver.Hom.op ((Category.assoc _ _ _).trans
        (cmScaledNormalInverseArrow_comp_inclusion D ρ p U V hVU e he g))
    · exact Subsingleton.elim _ _
  · change ((1 : Galois) * 1) * 1 = (1 : Galois) * 1
    rw [mul_one]

set_option maxRecDepth 8000 in
/-- The deck identity: for `V` normal in `U` and `g ∈ U`, the coefficient map `B` of the inverse
right translation `⟨V, 0⟩ ⟶ ⟨V, e⟩` by `g`, multiplied by `ℓ ^ e`, is `ℓ ^ e` times the inverse
image along its scheme map `σ` of the geometric reverse map `δ`, followed by the identification
`σ^* π^* ≅ π^*` of `σ ≫ π = π` and the coefficient map `A` of the inclusion `⟨V, e⟩ ⟶ ⟨U, 2e⟩`
along its scheme map `π`. -/
theorem cmHarrisScaledGeometricGaloisCoefficientDiagram_map_normal (U V : SmallCMLevel D)
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
    (e : ℕ) (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e) (g : U.obj.subgroup)
    (k : ℕ) [Etale ((schemes).map (smallCMInclusion D hVU))]
    (hσ : ((geometricGaloisSchemes).map (normalArrow U V hVU e he g k)).unop ≫
        ((geometricGaloisSchemes).map (inclusionArrow hVU e e he k)).unop =
      ((geometricGaloisSchemes).map (inclusionArrow hVU e e he k)).unop) :
    (ℓ ^ e) • (galoisCoefficients).map (normalArrow U V hVU e he g k) =
      (ℓ ^ e) • ((inverseImage ((geometricGaloisSchemes).map
            (normalArrow U V hVU e he g k)).unop Rcoeff).map
          (cmHarrisGeometricReverseMap D C preservation composition unitCoherence associativity
            comparison symmetry stability square universality dualityNaturality
            polarizationStability compatibility h htor q p ρ existence geometry hRigid hVU e e he
            k) ≫
        (inverseImageComp Rcoeff ((geometricGaloisSchemes).map (inclusionArrow hVU e e he k)).unop
          ((geometricGaloisSchemes).map (normalArrow U V hVU e he g k)).unop).hom.app _ ≫
        (inverseImageCongr Rcoeff hσ).hom.app _ ≫
        (galoisCoefficients).map (inclusionArrow hVU e e he k)) := by
  have hx := cmScaledGaloisArrow_normal_comp_inclusion D p ρ U V hVU e he g k
  -- the composition laws of the coefficient diagram for the three composites
  have h1 := (galoisCoefficients).map_comp (inclusionArrow hVU e e he k)
    (normalArrow U V hVU e he g k)
  have h2 := (galoisCoefficients).map_comp (selfArrow U (e + e) g k)
    (inclusionArrow hVU e e he k ≫ raiseArrow V e k)
  have h3 := (galoisCoefficients).map_comp (inclusionArrow hVU e e he k) (raiseArrow V e k)
  simp only [diagramInverseImageComp, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
    at h1 h2 h3
  rw [CoefficientDiagram.map_eq_of_eq _ hx, inverseImageCongr_hom_app_trans_assoc] at h2
  -- the self arrow by `g` and the raise of the exponent are trivial
  have hselfSch := cmSchemeTower_map_eq_id_of_mem D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q (smallCMSelfInverseArrow D U g)
    (smallCMSelfInverseArrow_mem D U g)
  have hselfGeom := cmGeometricSchemeTower_map_eq_id_of_mem D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q
    (smallCMSelfInverseArrow D U g) (smallCMSelfInverseArrow_mem D U g)
  have hA' := cmHarrisScaledGeometricGaloisCoefficientDiagram_map_sameLevel D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
    U (cmScaledSelfInverseArrow D ρ p U (e + e) g) (𝟙 (op k)) 1 1
    (fun hk φ hφ hE e' => by
      rw [one_smul]
      exact cmHarrisTransportSheafMap_eq_of_mem D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q existence geometry hRigid p ρ ⟨U, e + e⟩
        (cmScaledSelfInverseArrow D ρ p U (e + e) g) (smallCMSelfInverseArrow_mem D U g) hk φ hφ
        e')
    hselfSch hselfGeom
  have hDr := cmHarrisScaledGeometricGaloisCoefficientDiagram_map_sameLevel D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
    V (CMScaledLevel.raise D ρ p V (Nat.zero_le e)) (𝟙 (op k)) 1 (ℓ ^ e)
    (fun hk φ hφ hE e' => by
      have := cmHarrisTransportSheafMap_raise D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q existence geometry hRigid p ρ V
        (Nat.zero_le e) hk φ hφ e'
      rwa [Nat.sub_zero] at this)
    (CategoryTheory.Functor.map_id _ _) (CategoryTheory.Functor.map_id _ _)
  rw [one_smul, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
    cmGeometricGaloisInverseImageIso_one, inverseImageCongr_hom_app_trans_assoc] at hA'
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
    cmGeometricGaloisInverseImageIso_one, inverseImageCongr_hom_app_trans_assoc] at hDr
  have hψ : ((geometricGaloisSchemes).map (selfArrow U (e + e) g k)).unop = 𝟙 _ :=
    (cmScaledGeometricGaloisSchemes_map_sameLevel D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ U (cmScaledSelfInverseArrow D ρ p U (e + e) g)
      (𝟙 (op k)) 1 hselfGeom).trans
      (cmGeometricGaloisMap_app_one D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U)
  have hρ : ((geometricGaloisSchemes).map (raiseArrow V e k)).unop = 𝟙 _ :=
    (cmScaledGeometricGaloisSchemes_map_sameLevel D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ V
      (CMScaledLevel.raise D ρ p V (Nat.zero_le e)) (𝟙 (op k)) 1
      (CategoryTheory.Functor.map_id _ _)).trans
      (cmGeometricGaloisMap_app_one D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q V)
  have hL := comp_eq_of_trivial_factors Rcoeff _ _ _ _ _ _ _ _
    ((galoisCoefficients).map (inclusionArrow hVU e e he k))
    ((galoisCoefficients).map (normalArrow U V hVU e he g k))
    ((galoisCoefficients).map (inclusionArrow hVU e e he k ≫ normalArrow U V hVU e he g k))
    ((galoisCoefficients).map (selfArrow U (e + e) g k))
    ((galoisCoefficients).map (inclusionArrow hVU e e he k ≫ raiseArrow V e k))
    ((galoisCoefficients).map (raiseArrow V e k)) _ _ _ h1 h2 h3 hψ hA' hρ (ℓ ^ e) hDr hσ
  calc (ℓ ^ e) • (galoisCoefficients).map (normalArrow U V hVU e he g k)
      = (inverseImage ((geometricGaloisSchemes).map
            (normalArrow U V hVU e he g k)).unop Rcoeff).map ((ℓ ^ e) • 𝟙 _) ≫
          (galoisCoefficients).map (normalArrow U V hVU e he g k) := by
        rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id,
          Preadditive.nsmul_comp, Category.id_comp]
    _ = (inverseImage ((geometricGaloisSchemes).map
            (normalArrow U V hVU e he g k)).unop Rcoeff).map
          (cmHarrisGeometricReverseMap D C preservation composition unitCoherence associativity
            comparison symmetry stability square universality dualityNaturality
            polarizationStability compatibility h htor q p ρ existence geometry hRigid hVU e e he
            k) ≫
          ((inverseImage ((geometricGaloisSchemes).map
            (normalArrow U V hVU e he g k)).unop Rcoeff).map
            ((galoisCoefficients).map (inclusionArrow hVU e e he k)) ≫
          (galoisCoefficients).map (normalArrow U V hVU e he g k)) := by
        rw [← cmHarrisGeometricReverseMap_map D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q p ρ existence geometry hRigid hVU e e he k,
          CategoryTheory.Functor.map_comp, Category.assoc]
    _ = _ := by
        rw [hL, Preadditive.comp_nsmul]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
