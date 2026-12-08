import Langlands.Cohomology.DivisibleSystem.PowerReductionTransport
import Langlands.Cohomology.EtaleFiniteness.LocallyConstantValue
import Langlands.Shimura.Coefficients.EtaleExact
import Langlands.Shimura.Coefficients.TrivializationProof
import Langlands.Shimura.Coefficients.VaryingCoverInverse

/-! # Scalar reductions along varying étale torsors -/

noncomputable section

universe u

namespace Langlands.Shimura.Coefficients

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Cohomology Langlands.Cohomology.PowerReductionRefinement
open Langlands.Geometry.EtaleDerivedSections

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u}) {R : Type u} [CommRing R]

local notation "J" => Scheme.smallEtaleTopology X
local notation "Const" => constantSheaf (Scheme.smallEtaleTopology X) (ModuleCat R)

private theorem constantSheaf_map_smul {M N : ModuleCat.{u} R} (a : R) (c : M ⟶ N) :
    (Const).map (a • c) = a • (Const).map c := by
  let adj := constantSheafAdj J (ModuleCat.{u} R) (etaleIdIsTerminal X)
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_unit, adj.homEquiv_unit]
  have h := adj.unit.naturality (a • c)
  change (a • c) ≫ adj.unit.app N = adj.unit.app M ≫ ((Const).map (a • c)).hom.app _ at h
  change adj.unit.app M ≫ ((Const).map (a • c)).hom.app _ =
    adj.unit.app M ≫ (a • ((Const).map c).hom.app _)
  rw [← h, Linear.smul_comp, Linear.comp_smul]
  exact congrArg (a • ·) (adj.unit.naturality c)

private theorem productSheaf_map_smul (Y : X.Etale) {F G : ModuleSheaf X R}
    (a : R) (c : F ⟶ G) :
    (productSheaf J Y).map (a • c) = a • (productSheaf J Y).map c := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  rfl

/-- Invariant coefficient sections preserve scalar multiplication on maps of representations. -/
theorem etaleAssociatedFunctor_map_smul {G : Type u} [Group G]
    (Y : Action X.Etale G) {M N : Action (ModuleCat.{u} R) G} (a : R) (c : M ⟶ N) :
    (etaleAssociatedFunctor X Y).map (a • c) = a • (etaleAssociatedFunctor X Y).map c := by
  apply (cancel_mono (etaleAssociatedInclusion X Y N)).mp
  rw [Linear.smul_comp, etaleAssociatedInclusion_natural, etaleAssociatedInclusion_natural,
    Action.smul_hom, constantSheaf_map_smul, productSheaf_map_smul, Linear.comp_smul]

variable {D : ℕᵒᵖ ⥤ GrpCat.{u}} (Y : EquivariantDiagram D X.Etale)
variable (hY : ∀ i, IsFiniteGeometricTorsor X (Y.action i))
variable (M : EquivariantDiagram D (ModuleCat.{u} R))

local notation "system" => etaleAssociatedVaryingSystem X Y hY M

/-- The varying-cover reduction is a scalar-power cokernel whenever the
underlying module reduction is one. The cofork uses the actual sheaf transition. -/
theorem etaleAssociatedVaryingSystem_isPowerCokernelSystem {a : R} {r : ℕ → ℕ}
    (hM : IsPowerCokernelSystem a M.obj r) : IsPowerCokernelSystem a system r := by
  intro n m h
  obtain ⟨w, ⟨hc⟩⟩ := hM n m h
  let f := (homOfLE h).op
  let s := a ^ r n • 𝟙 (M.action (op m))
  let d := M.transition f
  let F := etaleAssociatedFunctor (R := R) X (Y.action (op m))
  let U := Action.forget (ModuleCat.{u} R) (D.obj (op m))
  have ws : s ≫ d = 0 := by
    apply U.map_injective
    rw [Functor.map_comp, Functor.map_zero]
    exact w
  have hC : IsColimit (CokernelCofork.ofπ d ws) :=
    isColimitOfReflects U ((isColimitMapCoconeCoforkEquiv' U ws).symm hc)
  have := etaleAssociatedFunctorPreservesFiniteColimits (R := R) X (Y.action (op m)) (hY _)
  let p := (etaleAssociatedComparisonIso X Y hY f).app M
  have hp : (system).map f ≫ p.hom = F.map d :=
    etaleAssociatedTransition_comparison X Y hY f M
  have hs : F.map s = a ^ r n • 𝟙 ((system).obj (op m)) := by
    change F.map (a ^ r n • 𝟙 _) = a ^ r n • 𝟙 (F.obj (M.action (op m)))
    exact (etaleAssociatedFunctor_map_smul X (Y.action (op m)) _ _).trans
      (congrArg (a ^ r n • ·) (F.map_id (M.action (op m))))
  have wF : F.map s ≫ F.map d = 0 := by
    rw [← F.map_comp, ws, F.map_zero]
  have wL : (a ^ r n • 𝟙 ((system).obj (op m))) ≫ (system).map f = 0 := by
    apply (cancel_mono p.hom).mp
    rw [Category.assoc, hp, ← hs, wF, zero_comp]
  refine ⟨wL, ⟨?_⟩⟩
  let cF := isColimitCoforkMapOfIsColimit' F ws hC
  let c := CokernelCofork.isColimitOfIsColimitOfIff' cF (a ^ r n • 𝟙 ((system).obj (op m)))
    (by intro Z g; rw [hs])
  exact IsColimit.ofIsoColimit c (Cofork.ext p.symm (by
    change F.map d ≫ p.inv = (system).map f
    exact (congrArg (· ≫ p.inv) hp.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg ((system).map f ≫ ·) p.hom_inv_id).trans (Category.comp_id _)))))

/-- Identify the scalar cokernel at a fine level with the actual coarse sheaf. -/
def etaleAssociatedVaryingSystemScalarCokernelIso {a : R} {r : ℕ → ℕ}
    (hM : IsPowerCokernelSystem a M.obj r) {n m : ℕ} (h : n ≤ m) :
    cokernel (a ^ r n • 𝟙 ((system).obj (op m))) ≅ (system).obj (op n) :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
    ((etaleAssociatedVaryingSystem_isPowerCokernelSystem X Y hY M hM n m h).choose_spec.some)

/-- The cokernel map in the canonical model is the original sheaf transition. -/
@[reassoc] theorem etaleAssociatedVaryingSystemScalarCokernelIso_π_hom
    {a : R} {r : ℕ → ℕ} (hM : IsPowerCokernelSystem a M.obj r) {n m : ℕ} (h : n ≤ m) :
    cokernel.π (a ^ r n • 𝟙 ((system).obj (op m))) ≫
      (etaleAssociatedVaryingSystemScalarCokernelIso X Y hY M hM h).hom =
    (system).map (homOfLE h).op :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

/-- Each level is locally constant with value the underlying coefficient module.
The trivialization uses the tautological lift on the corresponding torsor. -/
theorem etaleAssociatedVaryingSystem_locallyConstant (i : ℕᵒᵖ) :
    IsEtaleLocallyConstantWithValue ((system).obj i) (M.obj.obj i) := by
  refine isEtaleLocallyConstantWithValue_of_overPullbackIso
    (Y.obj.obj i) (hY i).2.2.1 (M.obj.obj i) ?_
  exact (constantAssociatedTrivializationOfSplitting J (Y.action i)
    (etaleTorsorSectionSplitting X _ (Y.action i) (hY i) R)).app (M.action i)

end Langlands.Shimura.Coefficients
