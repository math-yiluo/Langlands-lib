import Langlands.Endoscopy.Rigid.Global.DualTorusLift
import Langlands.Endoscopy.Rigid.Global.FundamentalSquare
import Langlands.Endoscopy.Rigid.Global.CoverCenters
import Langlands.GroupScheme.AlgebraicFundamentalGroupCentralIsogeny
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.GroupScheme.Torus.RationalCocharacterLift

/-! # Lifting a dual torus element along the simply connected dual cover -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.CompatibleChoices

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.AlgebraicFundamentalGroup DualTorusLift
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] {G Q : GroupScheme (Spec (CommRingCat.of F))}
  {p : G ⟶ Q} (a : CompatibleChoices p) (hp : IsAdjointQuotient p)

local notation "K" => AlgebraicClosure F
local notation "B" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- Map on cocharacters for the chosen maximal tori. -/
def adjointLattice : a.source.lattice K →ₗ[ℤ] a.target.lattice K :=
  a.source.torusLatticeMap a.target K ((B).map a.torusMap)

include hp in
/-- The central quotient identifies the two simply connected torus lattices
compatibly with their maps into the respective maximal tori. -/
theorem corootComparison :
    ∃ e : a.source.scLattice K ≃+ a.target.scLattice K, ∀ y,
      a.adjointLattice (a.source.corootMap K y) = a.target.corootMap K (e y) := by
  let Z : CommGroupScheme (Spec (CommRingCat.of F)) :=
    { kernel p with comm := hp.kernelCenter.isCentral.isCommMonObj }
  have hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (kernelι p)) p :=
    ⟨hp.flat, hp.surjective, hp.locallyOfFinitePresentation, rfl⟩
  obtain ⟨ψ, hψ⟩ := CentralTorus.exists_coverIso (Z := Z) (i := kernelι p)
    (b := a.source) (c := a.target) hp.isConnectedReductive
    hp.isAdjoint.isSemisimple.isConnectedReductive hq hp.kernelCenter.isCentral
  obtain ⟨φ, hφ⟩ := CentralTorus.exists_scTorusIso ψ hψ a.comm
  refine ⟨cocharacterLattice.congr ((B).mapIso φ), fun y => ?_⟩
  change (y ≫ (B).map a.source.scToTorus) ≫ (B).map a.torusMap =
    (y ≫ (B).map φ.hom) ≫ (B).map a.target.scToTorus
  rw [Category.assoc, Category.assoc, ← _root_.CategoryTheory.Functor.map_comp,
    ← _root_.CategoryTheory.Functor.map_comp, hφ]

include hp in
theorem adjointLattice_injOn_coroots :
    ∀ x ∈ a.source.corootImage K, a.adjointLattice x = 0 → x = 0 := by
  obtain ⟨e, he⟩ := a.corootComparison hp
  rintro _ ⟨y, rfl⟩ h
  rw [he] at h
  have hy := (a.target.corootMap_injective K) (h.trans (map_zero _).symm)
  rw [e.injective (hy.trans (map_zero _).symm), map_zero]

include hp in
theorem adjointLattice_onto_coroots :
    ∀ x ∈ a.target.corootImage K, ∃ y ∈ a.source.corootImage K, a.adjointLattice y = x := by
  obtain ⟨e, he⟩ := a.corootComparison hp
  rintro _ ⟨z, rfl⟩
  obtain ⟨y, rfl⟩ := e.surjective z
  exact ⟨_, ⟨y, rfl⟩, he y⟩

theorem source_torsionFree : Module.IsTorsionFree ℤ (a.source.lattice K) :=
  RationalCocharacterLift.torsionFree_cocharacterLattice K
    (IsTorus.baseChange («K» := K) a.source.isMaximal.1)

include hp in
theorem exists_scLift (s : Multiplicative (a.source.lattice K) →* ℂˣ) :
    ∃ t, Above (a.source.corootImage K) a.adjointLattice s t := by
  let := a.source_torsionFree
  exact exists_above _ _ (a.adjointLattice_injOn_coroots hp) s

include hp in
theorem exists_adjustmentFactors {s z : Multiplicative (a.source.lattice K) →* ℂˣ}
    {t : Multiplicative (a.target.lattice K) →* ℂˣ}
    (ht : Above (a.source.corootImage K) a.adjointLattice s t)
    (hz : ∀ x ∈ a.source.corootImage K, z (ofAdd x) = 1) :
    Nonempty (Factors (a.source.corootImage K) a.adjointLattice
      (adjustment a.adjointLattice s t z)) := by
  let := a.source_torsionFree
  exact adjustment_factors _ _ (a.adjointLattice_injOn_coroots hp) ht hz

variable {y : Multiplicative (a.source.lattice (AlgebraicClosure F)) →* ℂˣ}
  (c : Factors (a.source.corootImage (AlgebraicClosure F)) a.adjointLattice y)

include hp in
theorem scFactor_central : ∀ x ∈ a.target.corootImage K, c.sc (ofAdd x) = 1 := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := a.adjointLattice_onto_coroots hp x hx
  exact c.central z hz

variable [CharZero F]

/-- The simply connected factor as a character of the algebraic fundamental
group of the adjoint quotient, in its default presentation. -/
def scFactor : Multiplicative
    (fundamentalGroup F Q K hp.isAdjoint.isSemisimple.isConnectedReductive) →* ℂˣ :=
  let l := (MonoidHom.toAdditiveRight c.sc).toIntLinearMap
  let h : a.target.corootImage K ≤ LinearMap.ker l :=
    fun x hx => congrArg Additive.ofMul (a.scFactor_central hp c x hx)
  let e := changePresentation K
    (chosenChoice F Q hp.isAdjoint.isSemisimple.isConnectedReductive) a.target
  MonoidHom.toAdditiveRight.symm (((a.target.corootImage K).liftQ l h).comp
    e.toLinearMap).toAddMonoidHom

theorem scFactor_apply (x : a.target.lattice K) :
    a.scFactor hp c (ofAdd ((changePresentation K
      (chosenChoice F Q hp.isAdjoint.isSemisimple.isConnectedReductive) a.target).symm
        (a.target.projection K x))) = c.sc (ofAdd x) := by
  let e := changePresentation K
    (chosenChoice F Q hp.isAdjoint.isSemisimple.isConnectedReductive) a.target
  let l := (MonoidHom.toAdditiveRight c.sc).toIntLinearMap
  have h : a.target.corootImage K ≤ LinearMap.ker l :=
    fun z hz => congrArg Additive.ofMul (a.scFactor_central hp c z hz)
  change Additive.toMul (((a.target.corootImage K).liftQ l h)
    (e (e.symm (a.target.projection K x)))) = _
  rw [e.apply_symm_apply]
  rfl

end Langlands.Endoscopy.Rigid.Global.CompatibleChoices
