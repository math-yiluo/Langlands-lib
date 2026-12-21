import Langlands.Endoscopy.Weighted.ScalarPinning
import Langlands.GroupScheme.Reductive.StarActionHom

/-! # Character and root actions on the transported pinning -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ScalarPinning

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open StarActionFiniteStage StarActionIndependence
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000
set_option maxRecDepth 9000

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
  (K L : Type u) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [Algebra E L] [IsScalarTower F E L] [IsScalarTower F K L]

local notation "b" => algebraBaseMap F K
local notation "s" => algebraBaseMap F E
local notation "t" => algebraBaseMap K L
local notation "c" => algebraBaseMap E L
local notation "d" => algebraBaseMap F L

/-- Pull a character through the square using the direct extension to `L` as intermediary. -/
def pull (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (χ : characterLattice ((CommGroupScheme.baseChange s).obj T)) :
    characterLattice ((CommGroupScheme.baseChange t).obj ((CommGroupScheme.baseChange b).obj T)) :=
  characterTowerEquiv F K L T
    (towerCharacterOf s c T d (algebraBaseMap_comp_algebraBaseMap F E L) χ)

theorem pull_comp {T U : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ U)
    (χ : characterLattice ((CommGroupScheme.baseChange s).obj U)) :
    pull K L T ((CommGroupScheme.baseChange s).map f ≫ χ) =
      (CommGroupScheme.baseChange t).map ((CommGroupScheme.baseChange b).map f) ≫ pull K L U χ := by
  unfold pull
  rw [← characterTowerEquiv_comp]
  apply congrArg (characterTowerEquiv F K L T)
  change (torusTowerIso F E L T).hom ≫ characterLattice.baseChange c _ (_ ≫ χ) =
    _ ≫ (torusTowerIso F E L U).hom ≫ _
  rw [characterLattice.baseChange_precomp, ← Category.assoc, ← torusTowerIso_hom_naturality,
    Category.assoc]

private theorem replace_composite {B R S V : Scheme.{u}} (b₁ : R ⟶ B) (b₂ : S ⟶ B)
    (s₁ : V ⟶ R) (s₂ : V ⟶ S) (T : CommGroupScheme B) (v : V ⟶ B)
    (h₁ : s₁ ≫ b₁ = v) (h₂ : s₂ ≫ b₂ = v)
    (χ : characterLattice ((CommGroupScheme.baseChange b₁).obj T)) :
    (towerIsoOf b₂ s₂ T v h₂).inv ≫ towerCharacterOf b₁ s₁ T v h₁ χ =
      (towerIso b₂ s₂ T).inv ≫ towerCharacterOf b₁ s₁ T (s₂ ≫ b₂) (h₁.trans h₂.symm) χ := by
  subst h₂
  simp only [towerIsoOf, eqToIso_refl, Iso.refl_trans, towerCharacterOf]

theorem pull_tower (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (χ : characterLattice ((CommGroupScheme.baseChange s).obj T)) :
    pull K L T χ = (towerIso b t T).inv ≫ towerCharacterOf s c T (t ≫ b)
      ((algebraBaseMap_comp_algebraBaseMap F E L).trans
        (algebraBaseMap_comp_algebraBaseMap F K L).symm) χ :=
  replace_composite s b c t T d (algebraBaseMap_comp_algebraBaseMap F E L)
    (algebraBaseMap_comp_algebraBaseMap F K L) χ

variable {K L} (σ : E ≃ₐ[F] E) (τ : L ≃ₐ[K] L)
    (h : ∀ x, τ (algebraMap E L x) = algebraMap E L (σ x))

include h in
/-- Compatible automorphisms act compatibly on the two geometric character lattices. -/
theorem pull_galois (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (χ : characterLattice ((CommGroupScheme.baseChange s).obj T)) :
    pull K L T (characterLattice.galoisRepresentation F E T σ χ) =
      characterLattice.galoisRepresentation K L ((CommGroupScheme.baseChange b).obj T) τ
        (pull K L T χ) := by
  unfold pull
  rw [← characterTowerEquiv_galoisRepresentation]
  exact congrArg (characterTowerEquiv F K L T)
    (towerCharacterOf_transport s c T d (algebraBaseMap_comp_algebraBaseMap F E L)
      (galoisBaseMap F E σ) (galoisBaseMap_over F E σ)
      (galoisBaseMap F L (τ.restrictScalars F)) (galoisBaseMap_over F L (τ.restrictScalars F))
      (algebraBaseMap_comp_galoisBaseMap σ (τ.restrictScalars F) h) χ)

variable (K L) [Algebra.IsAlgebraic E L]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (P : GaloisPinningData F E G)

theorem datum_weight (χ : characterLattice P.toSplitPinning.torus) :
    (datum K L P).weightMap χ = pull K L P.torus χ := by
  change ((torusTowerIso F K L P.torus).inv ≫ (torusTowerIso F E L P.torus).hom) ≫
    characterLattice.baseChange c _ χ = _
  exact Category.assoc _ _ _

theorem coordinates_weight {D : BasedDatum} {S : Set D.I}
    (A : LeviCoordinates P.toSplitPinning D S) (x : D.X) :
    (coordinates K L P A).weight x = pull K L P.torus (A.weight x) :=
  datum_weight K L P _

theorem support : (extend K L P).base.support = P.base.support :=
  (torusTransportBase_support (torusIso K L P)
    (P.toSplitPinning.baseChangeRootDatum (F := L))
    (P.toSplitPinning.baseChangeBase (F := L))).trans
      (P.toSplitPinning.baseChangeBase_support (F := L))

variable {K L} [LocallyOfFiniteType G.X.hom]
include h

theorem action (χ : characterLattice P.toSplitPinning.torus) :
    (datum K L P).weightMap ((P.galoisAction σ).weightMap χ) =
      ((extend K L P).galoisAction τ).weightMap ((datum K L P).weightMap χ) := by
  rw [galoisAction_weightMap_apply, galoisAction_weightMap_apply, datum_weight, datum_weight]
  exact pull_galois σ τ h P.torus χ

theorem index (a : P.rootIndex) :
    (P.galoisAction σ).indexEquiv a = ((extend K L P).galoisAction τ).indexEquiv a :=
  RootHomStar.index_intertwine (datum K L P).toHom (P.galoisAction σ)
    ((extend K L P).galoisAction τ) (action σ τ h P) a

theorem based (hb : P.galoisAction σ ∈ P.toSplitPinning.basedRootDatumAut) :
    (extend K L P).galoisAction τ ∈ (extend K L P).toSplitPinning.basedRootDatumAut := by
  intro a
  change a ∈ (extend K L P).base.support ↔
    ((extend K L P).galoisAction τ).indexEquiv a ∈ (extend K L P).base.support
  rw [support, ← index σ τ h P]
  exact hb a

end Langlands.Endoscopy.Weighted.ScalarPinning
