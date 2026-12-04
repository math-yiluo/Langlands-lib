import Langlands.Shimura.PEL.HarrisTaylorCMComplexCoefficientCoverUniformization
import Langlands.Shimura.PEL.HarrisTaylorCMBettiCoefficientSectionsSystem
import Langlands.Shimura.Coefficients.TopologicalAssociatedSections
import Langlands.Topology.LocalHomeomorphOpenProduct
import Langlands.Topology.DiscreteProductCoverOpens

/-! # Betti sections of the finite classical coefficient covers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.PointTopology

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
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

set_option hygiene false in
local notation "geometricOver" => cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable (U : SmallCMLevel D) [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

set_option hygiene false in
local notation "R" => HarrisCoefficientIntegers K p

open Langlands.AlgebraicGeometry.PointTopology

variable (u : CMHarrisComplexUniformization D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q)

set_option hygiene false in
local notation "complexOver" => cmHarrisComplexOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding
set_option hygiene false in
local notation "X" => (complexOver).obj U
set_option hygiene false in
local notation "m" => harrisCoefficientPrime p
set_option hygiene false in
local notation "hm" => harrisCoefficientPrime_ne_zero p
set_option hygiene false in
local notation "covers" => cmHarrisComplexCoefficientEtaleDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p
  existence geometry hRigid
set_option hygiene false in
local notation "levels" => cmHarrisCoefficientLevels D ρ p U m hm
set_option hygiene false in
local notation "incl(" i ")" => (cmHarrisCoefficientLevelProjection D ρ p U m hm).app i
set_option hygiene false in
local notation "topCover(" i ")" => (ArtinComparison.classicalSiteMap X).obj ((covers).obj.obj i)
set_option hygiene false in
local notation "coverIso(" i ")" => cmHarrisComplexCoefficientCoverLevelIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p
  existence geometry hRigid i
set_option hygiene false in
local notation "baseHomeo(" V ")" => CMHarrisComplexUniformization.baseChangedHomeomorph D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q u V
set_option hygiene false in
local notation "transport(" f ")" => (C.tower.map ((cmHarrisInverseOppositeLevel D).map f))

open Langlands.Topology Langlands.Shimura.Coefficients
open TopCat.LocalHomeomorphOver

local instance classicalSectionsIndexTopology : TopologicalSpace u.index := ⊥
local instance classicalSectionsIndexDiscrete : DiscreteTopology u.index := ⟨rfl⟩
local instance (V : SmallCMLevel D) : TopologicalSpace (RingPoint ℂ ((complexOver).obj V) ℂ) :=
  schemePointTopology ℂ ((complexOver).obj V) ℂ

set_option hygiene false in
local notation "Sh" => cmHarrisComplexPoints D C U
set_option hygiene false in
local notation "Xcl" => ArtinComparison.complexPoints X
set_option hygiene false in
local notation "G(" i ")" => (cmHarrisCoefficientGroups D ρ p U m hm).obj i
set_option hygiene false in
local notation "Csys" => cmHarrisCoefficientDiagram D ρ p U m hm
set_option hygiene false in
local notation "Y(" i ")" => ((ArtinComparison.classicalSiteMap X).mapAction (G(i))).obj ((covers).action i)
set_option hygiene false in
local notation "M(" i ")" => (Csys).action i
set_option hygiene false in
local notation "S" => topology Xcl
set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R
set_option hygiene false in
local notation "E(" i ")" => cmHarrisComplexCoefficientCoverHomeomorph D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry hRigid u i
set_option hygiene false in
local notation "W(" O ")" => (opensInclusion Xcl).obj O
set_option hygiene false in
local notation "deck(" O "," i "," a ")" => cmHarrisBettiCoefficientDeck D C ρ p U m hm O (i).unop a
set_option hygiene false in
local notation "Sec(" O "," i ")" => cmHarrisBettiCoefficientSections D C ρ p U m hm O (i).unop

private instance : HasSheafify S Mod :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence (Opens.grothendieckTopology Xcl) S (opensInclusion Xcl)

/-- The actual open of the Betti level induced on a specified copy of the complex level. -/
abbrev cmHarrisCoefficientComponentOpen (O : Opens Xcl) (j : u.index) : Opens Sh :=
  productComponentOpen (baseHomeo(U)) O j

set_option hygiene false in
local notation "U(" O "," j ")" => cmHarrisCoefficientComponentOpen D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U u O j

/-- The domain of the product with an open is the disjoint union of the fine
preimages on the corresponding Betti copies. -/
def cmHarrisCoefficientOpenProductHomeomorph (O : Opens Xcl) (i : ℕᵒᵖ) :
    ((Y(i)).V ⨯ W(O)).left ≃ₜ Σ j : u.index,
      (transport(incl(i)) ⁻¹' (U(O,j) : Set Sh)) :=
  (productOpenPreimageHomeomorph (Y(i)).V O).trans
    (productComponentPreimageHomeomorph (baseHomeo(U)) (E(i)) (Y(i)).V.hom (transport(incl(i)))
      (cmHarrisComplexCoefficientCoverHomeomorph_projection D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U ρ p existence geometry hRigid u i) O)

set_option hygiene false in
local notation "e(" O "," i ")" => cmHarrisCoefficientOpenProductHomeomorph D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O i

@[simp] theorem cmHarrisCoefficientOpenProductHomeomorph_fst (O : Opens Xcl) (i : ℕᵒᵖ)
    (x : ((Y(i)).V ⨯ W(O)).left) :
    ((e(O,i) x).1, (e(O,i) x).2.val) = E(i) ((prod.fst : (Y(i)).V ⨯ W(O) ⟶ _).left x) := by
  unfold cmHarrisCoefficientOpenProductHomeomorph
  simp only [Homeomorph.trans_apply, productComponentPreimageHomeomorph_index,
    productComponentPreimageHomeomorph_val, productOpenPreimageHomeomorph_val]
  exact Prod.mk.eta

private theorem cmHarrisCoefficientOpenProductHomeomorph_deck (O : Opens Xcl) (i : ℕᵒᵖ)
    (j : u.index) (a : U.obj.subgroup) (x : transport(incl(i)) ⁻¹' (U(O,j) : Set Sh)) :
    e(O,i) (productDeckPoint (Y(i)) W(O) (QuotientGroup.mk a) ((e(O,i)).symm ⟨j, x⟩)) =
      ⟨j, deck(U(O,j),i,a) x⟩ := by
  let y := (e(O,i)).symm ⟨j, x⟩
  let proj : (Y(i)).V ⨯ W(O) ⟶ (Y(i)).V := prod.fst
  have hy : E(i) (proj.left y) = (j, x.val) :=
    (cmHarrisCoefficientOpenProductHomeomorph_fst D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O i y).symm.trans
      (congrArg (fun z => (z.1, z.2.val)) ((e(O,i)).apply_symm_apply ⟨j, x⟩))
  have hproj : proj.left (productDeckPoint (Y(i)) W(O) (QuotientGroup.mk a) y) =
      ((ArtinComparison.classicalSiteMap X).map ((covers).ρ i (QuotientGroup.mk a)).asHom).left
        (proj.left y) :=
    ConcreteCategory.congr_hom (congrArg (fun f => f.left) (prod.map_fst ((Y(i)).ρ (QuotientGroup.mk a)).asHom
      (𝟙 W(O)))) y
  have hz := cmHarrisCoefficientOpenProductHomeomorph_fst D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O i
      (productDeckPoint (Y(i)) W(O) (QuotientGroup.mk a) y)
  change _ = E(i) (proj.left (productDeckPoint (Y(i)) W(O) (QuotientGroup.mk a) y)) at hz
  rw [hproj, cmHarrisComplexCoefficientCoverHomeomorph_deck, hy] at hz
  exact Sigma.subtype_ext (congrArg Prod.fst hz) (congrArg Prod.snd hz)

/-- Equivariant locally constant sections of the complex coefficient cover split
into the actual finite Betti section modules, over the induced opens. -/
def cmHarrisCoefficientOpenProductSectionsEquiv (O : Opens Xcl) (i : ℕᵒᵖ) :
    topologicalAssociatedSections R (Y(i)) (M(i)) W(O) ≃ₗ[R] (∀ j : u.index, Sec(U(O,j),i)) := by
  let T := topologicalAssociatedSections R (Y(i)) (M(i)) W(O)
  let L : T →ₗ[R] (∀ j, Sec(U(O,j),i)) :=
    { toFun := fun t j => ⟨fun x => t.val ((e(O,i)).symm ⟨j, x⟩),
        t.val.isLocallyConstant.comp_continuous ((e(O,i)).symm.continuous.comp continuous_sigmaMk),
        fun a x => by
          beta_reduce
          rw [← cmHarrisCoefficientOpenProductHomeomorph_deck D C preservation composition
            unitCoherence associativity comparison symmetry stability square universality dualityNaturality
            polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O i j a x,
            Homeomorph.symm_apply_apply, t.property]
          rfl⟩
      map_add' _ _ := funext fun _ => Subtype.ext rfl
      map_smul' _ _ := funext fun _ => Subtype.ext rfl }
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro t t' ht
    apply Subtype.ext
    ext x
    obtain ⟨⟨j, y⟩, rfl⟩ := (e(O,i)).symm.surjective x
    exact congrArg (fun v => (v j).val y) ht
  · intro f
    let v : LocallyConstant (Σ j : u.index, (transport(incl(i)) ⁻¹' (U(O,j) : Set Sh))) (M(i)).V :=
      (locallyConstantSigmaEquiv R (M(i)).V).symm (fun j => ⟨(f j).val, (f j).property.1⟩)
    let t := LocallyConstant.comap (ContinuousMap.mk (e(O,i)) (e(O,i)).continuous) v
    refine ⟨⟨t, ?_⟩, ?_⟩
    · intro a x
      induction a using QuotientGroup.induction_on with
      | H a =>
        obtain ⟨⟨j, y⟩, rfl⟩ := (e(O,i)).symm.surjective x
        change v (e(O,i) (productDeckPoint (Y(i)) W(O) (QuotientGroup.mk a) ((e(O,i)).symm ⟨j, y⟩))) =
          ((M(i)).ρ (QuotientGroup.mk a)).asHom (v (e(O,i) ((e(O,i)).symm ⟨j, y⟩)))
        rw [cmHarrisCoefficientOpenProductHomeomorph_deck, Homeomorph.apply_symm_apply]
        exact (f j).property.2 a y
    · funext j
      apply Subtype.ext
      funext y
      change v (e(O,i) ((e(O,i)).symm ⟨j, y⟩)) = (f j).val y
      rw [Homeomorph.apply_symm_apply]
      rfl

/-- On an open of the complex level, sections of the actual associated sheaf
are precisely the finite Betti sections on its copies. -/
def cmHarrisClassicalAssociatedSectionsIso (O : Opens Xcl) (i : ℕᵒᵖ) :
    ((constantAssociatedFunctor S (Y(i))).obj (M(i))).obj.obj (op W(O)) ≅
      ModuleCat.of R (∀ j : u.index, Sec(U(O,j),i)) :=
  constantTopologicalAssociatedSectionsIso R (Y(i)) (M(i)) W(O) ≪≫
    (cmHarrisCoefficientOpenProductSectionsEquiv D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O i).toModuleIso

set_option hygiene false in
local notation "L(" O "," i ")" => cmHarrisClassicalAssociatedSectionsIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O i

@[simp] theorem cmHarrisClassicalAssociatedSectionsIso_hom_apply (O : Opens Xcl) (i : ℕᵒᵖ)
    (s : ((constantAssociatedFunctor S (Y(i))).obj (M(i))).obj.obj (op W(O)))
    (j : u.index) (x : transport(incl(i)) ⁻¹' (U(O,j) : Set Sh)) :
    ((L(O,i)).hom s j).val x =
      constantAssociatedSectionFunction R (Y(i)) (M(i)) W(O) s ((e(O,i)).symm ⟨j, x⟩) := rfl

/-- The projections from the original uniformization domain define compatible
points at the fine levels, and their lifts to the complex cover commute with
its transition maps. -/
theorem cmHarrisCoefficientOpenProductHomeomorph_map (O : Opens Xcl) {i j : ℕᵒᵖ}
    (f : i ⟶ j) (a : u.index)
    (x : cmHarrisComplexProjection D C U ⁻¹' (U(O,a) : Set Sh)) :
    (prod.map ((ArtinComparison.classicalSiteMap X).map ((covers).obj.map f)) (𝟙 W(O))).left
      ((e(O,i)).symm ⟨a, cmHarrisBettiCoefficientProjection D C ρ p U m hm (U(O,a)) i.unop x⟩) =
    (e(O,j)).symm ⟨a, cmHarrisBettiCoefficientProjection D C ρ p U m hm (U(O,a)) j.unop x⟩ := by
  apply (e(O,j)).injective
  rw [Homeomorph.apply_symm_apply]
  have h₁ := cmHarrisCoefficientOpenProductHomeomorph_fst D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O j
    ((prod.map ((ArtinComparison.classicalSiteMap X).map ((covers).obj.map f)) (𝟙 W(O))).left
      ((e(O,i)).symm ⟨a, cmHarrisBettiCoefficientProjection D C ρ p U m hm (U(O,a)) i.unop x⟩))
  have h₂ := cmHarrisCoefficientOpenProductHomeomorph_fst D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O i
    ((e(O,i)).symm ⟨a, cmHarrisBettiCoefficientProjection D C ρ p U m hm (U(O,a)) i.unop x⟩)
  rw [Homeomorph.apply_symm_apply] at h₂
  let projI : (Y(i)).V ⨯ W(O) ⟶ (Y(i)).V := prod.fst
  let projJ : (Y(j)).V ⨯ W(O) ⟶ (Y(j)).V := prod.fst
  have hf : projJ.left ((prod.map ((ArtinComparison.classicalSiteMap X).map ((covers).obj.map f))
        (𝟙 W(O))).left ((e(O,i)).symm ⟨a, cmHarrisBettiCoefficientProjection D C ρ p U m hm
          (U(O,a)) i.unop x⟩)) =
      ((ArtinComparison.classicalSiteMap X).map ((covers).obj.map f)).left
        (projI.left ((e(O,i)).symm ⟨a, cmHarrisBettiCoefficientProjection D C ρ p U m hm
          (U(O,a)) i.unop x⟩)) :=
    ConcreteCategory.congr_hom (congrArg (fun g => g.left)
      (prod.map_fst ((ArtinComparison.classicalSiteMap X).map ((covers).obj.map f)) (𝟙 W(O))))
      ((e(O,i)).symm ⟨a, cmHarrisBettiCoefficientProjection D C ρ p U m hm (U(O,a)) i.unop x⟩)
  change _ = E(j) (projJ.left _) at h₁
  change _ = E(i) (projI.left _) at h₂
  rw [hf, cmHarrisComplexCoefficientCoverHomeomorph_map, ← h₂] at h₁
  change _ = Prod.map id (transport((levels).map f))
    (a, cmHarrisComplexProjection D C ((levels).obj i) x.val) at h₁
  rw [show (levels).map f = smallCMInclusion D
    (cmHarrisCoefficientLevel_antitone D ρ p U m hm (leOfHom f.unop)) by rfl] at h₁
  simp only [Prod.map_apply, id_eq] at h₁
  apply Sigma.subtype_ext
  · exact congrArg Prod.fst h₁
  · exact (congrArg Prod.snd h₁).trans
      (cmHarrisComplexPointTower_inclusion_projection D C
        (cmHarrisCoefficientLevel_antitone D ρ p U m hm (leOfHom f.unop)) x.val)

/-- Inclusion of opens acts by inclusion on each induced Betti open. -/
theorem cmHarrisCoefficientComponentOpen_mono {O O' : Opens Xcl} (hO : O' ≤ O) (j : u.index) :
    U(O',j) ≤ U(O,j) :=
  fun _ hx => hO hx

/-- In the split cover, restriction of an open preserves the label and the fine point. -/
theorem cmHarrisCoefficientOpenProductHomeomorph_restrict {O O' : Opens Xcl} (hO : O' ≤ O)
    (i : ℕᵒᵖ) (j : u.index) (x : transport(incl(i)) ⁻¹' (U(O',j) : Set Sh)) :
    (prod.map (𝟙 (Y(i)).V) ((opensInclusion Xcl).map (homOfLE hO))).left
      ((e(O',i)).symm ⟨j, x⟩) =
    (e(O,i)).symm ⟨j, Set.inclusion (Set.preimage_mono
      (cmHarrisCoefficientComponentOpen_mono D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U u hO j)) x⟩ := by
  let b := (opensInclusion Xcl).map (homOfLE hO)
  let y := (e(O',i)).symm ⟨j, x⟩
  apply (e(O,i)).injective
  rw [Homeomorph.apply_symm_apply]
  have hl := cmHarrisCoefficientOpenProductHomeomorph_fst D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O i
    ((prod.map (𝟙 (Y(i)).V) b).left y)
  have hr := cmHarrisCoefficientOpenProductHomeomorph_fst D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O' i y
  let proj : (Y(i)).V ⨯ W(O) ⟶ (Y(i)).V := prod.fst
  let proj' : (Y(i)).V ⨯ W(O') ⟶ (Y(i)).V := prod.fst
  have hf : proj.left ((prod.map (𝟙 (Y(i)).V) b).left y) = proj'.left y := by
    have := ConcreteCategory.congr_hom (congrArg (fun g => g.left)
      (prod.map_fst (𝟙 (Y(i)).V) b)) y
    simp only [Category.comp_id] at this
    exact this
  change _ = E(i) (proj.left _) at hl
  change _ = E(i) (proj'.left _) at hr
  rw [hf, ← hr] at hl
  change _ = ((e(O',i) ((e(O',i)).symm ⟨j, x⟩)).1,
    (e(O',i) ((e(O',i)).symm ⟨j, x⟩)).2.val) at hl
  rw [Homeomorph.apply_symm_apply] at hl
  exact Sigma.subtype_ext (congrArg Prod.fst hl) (congrArg Prod.snd hl)

/-- The pointwise description of the associated section commutes with restriction. -/
theorem cmHarrisClassicalAssociatedSectionsIso_hom_restrict {O O' : Opens Xcl} (hO : O' ≤ O)
    (i : ℕᵒᵖ) (s : ((constantAssociatedFunctor S (Y(i))).obj (M(i))).obj.obj (op W(O)))
    (j : u.index) (x : transport(incl(i)) ⁻¹' (U(O',j) : Set Sh)) :
    ((L(O',i)).hom (((constantAssociatedFunctor S (Y(i))).obj (M(i))).obj.map
        ((opensInclusion Xcl).map (homOfLE hO)).op s) j).val x =
      ((L(O,i)).hom s j).val (Set.inclusion (Set.preimage_mono
        (cmHarrisCoefficientComponentOpen_mono D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q U u hO j)) x) := by
  rw [cmHarrisClassicalAssociatedSectionsIso_hom_apply,
    cmHarrisClassicalAssociatedSectionsIso_hom_apply, constantAssociatedSectionFunction_restrict,
    cmHarrisCoefficientOpenProductHomeomorph_restrict]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
