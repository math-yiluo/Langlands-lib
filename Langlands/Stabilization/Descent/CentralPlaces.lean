import Langlands.Stabilization.Descent.PlaceDescent
import Langlands.Stabilization.Descent.DescentCentralLiftProof
import Langlands.Endoscopy.Rigid.DerivedCentreStructure
import Langlands.GroupScheme.Adjoint.ExistenceProof

/-! # Central lifts of the selected geometric double classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.TwistedConjugacy Langlands.Endoscopy.StableOrbit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

namespace Langlands.Stabilization.Descent.PlaceDescent

open GroupScheme NumberFieldHasseKernel Global DescentInclusion AdjointLocalization
open Endoscopy.LocalDuality

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))}
  {Z : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [Smooth G.X.hom] (i : I ⟶ G) [Mono i.hom.hom]

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "D" => globalInclusion i
local notation "E" => localInclusion i

/-- The selected global representatives for a family of local test sets. -/
def selected (K : ∀ v : Place F, Set (E v).Y) : Set (D).Y :=
  {y | ∀ v, (restriction i v).meets (K v) y}

/-- The representatives with boundary in the scheme-theoretic centre. -/
def centralAt (v : Place F) : Set (E v).Y :=
  {k | ∀ σ, ((E v).cocycle k).val σ ∈ (center I).carrier _}

/-- The local centrality test can be read on points of any scheme representing the centre. -/
theorem mem_centralAt_iff {j : Z.toGrp ⟶ I} (hj : IsSchemeTheoreticCenter j)
    (v : Place F) (k : (E v).Y) :
    k ∈ centralAt i v ↔ ∀ σ, ((E v).cocycle k).val σ ∈ (localMap j v).range := by
  unfold centralAt
  rw [← hj.2]
  rfl

/-- The central lift of VII.7.3 for all places of the number field.
The centre and its inclusion are allowed to be any representing group scheme. -/
theorem centralLift (hI : IsConnectedReductive I) (j : Z.toGrp ⟶ I)
    (hj : IsSchemeTheoreticCenter j) (K : ∀ v : Place F, Set (E v).Y)
    (hK : ∀ v, K v ⊆ centralAt i v) :
    (∀ y ∈ selected i K, ∃ (a : GeometricPoints I) (w : (D).Y), w.val = geomMap i a * y.val ∧
      w ∈ selected i K ∧ (D).doubleClass w = (D).doubleClass y ∧
      (∀ σ, ((D).cocycle w).val σ ∈ Subgroup.center (GeometricPoints I)) ∧
      (∀ (σ : Γ) (t : GeometricPoints I), σ • (w.val⁻¹ * geomMap i t * w.val) =
        w.val⁻¹ * geomMap i (σ • t) * w.val) ∧
      ∃ z : Endoscopy.TwistedConjugacy.Cocycle Γ (GeometricPoints Z.toGrp),
        IsLocallyConstant z.val ∧ ∀ σ, geomMap j (z.val σ) = ((D).cocycle w).val σ) ∧
    (D).invClass '' selected i K ⊆ Set.range (mapContinuousH1 (geomMap j) (geom_equivariant j)) := by
  obtain ⟨A, p, hp⟩ := adjointQuotientExistence F I hI
  let : Mono j.hom.hom := hj.isRepresentedBy.1
  let : CommGroup (GeometricPoints Z.toGrp) := Hom.commGroup
  have hi : Function.Injective (geomMap j) := fun _ _ h => (cancel_mono j.hom.hom).mp h
  have hker : (geomMap p).ker = (geomMap j).range := by
    ext x
    change x ≫ p.hom.hom = 1 ↔ x ∈ (SubgroupFunctor.range j).carrier _
    rw [hj.2, hp.mem_center_iff_comp_eq_one]
  have hc : (geomMap j).range ≤ Subgroup.center (GeometricPoints I) := by
    rintro _ ⟨x, rfl⟩
    exact Subgroup.mem_center_iff.mpr fun y => (commute_of_mem_center (hj.isCentral _ x) y).eq.symm
  refine descentCentralLift Γ _ _ D (Place F) galois (points I) (points G) E (restriction i) K
    (GeometricPoints Z.toGrp) (GeometricPoints A) (geomMap j) (geom_equivariant j)
    (geomMap p) (geom_equivariant p) hi (hp.affinePointsTarget_surjective _) hker hc (points A)
    (localMap p) (fun v => Lie.affineMap A (embedding v)) (fun v => extend_smul A (embedding v))
    (local_equivariant p) (square p) ?_ (neutral_of_places A hp.isAdjoint)
  exact fun v k hk σ => (hp.mem_center_iff_comp_eq_one _ _).mp (hK v hk σ)

end Langlands.Stabilization.Descent.PlaceDescent
