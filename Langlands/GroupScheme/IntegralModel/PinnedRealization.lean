import Langlands.GroupScheme.Reductive.PinnedCoverModel
import Langlands.GroupScheme.Reductive.PinnedIsomorphismProof
import Langlands.GroupScheme.Reductive.LocalSplitFieldComparison
import Langlands.GroupScheme.Rational.StandardCocharacterFiniteness
import Langlands.GroupScheme.IntegralModel

/-! # Integral realizations of prescribed field pinnings -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme

namespace AffinePinnedModel

open CoordinateRootDatum

variable (M : AffinePinnedModel.{u}) (K : Type u) [Field K]

theorem fieldBasis_mem_iff (a : M.rootIndex) :
    a ∈ (M.basis.map (fieldRealizationEquiv K M.rootDatum)).support ↔
    a ∈ M.basis.support := by
  classical
  rw [RootPairing.Base.support_map_eq]
  change a ∈ M.basis.support.image (Equiv.refl M.rootIndex) ↔ _
  simp

variable [Algebra M.ring K]

theorem fieldWeightSpace_eq (a : M.rootIndex) :
    splitTorus.exponentWeightSpace M.coordinates (M.scalarExtension K).group
        (M.scalarExtension K).inclusion (M.rootDatum.root a) =
      weightSpace (T := splitTorus.commGroupScheme (Spec (CommRingCat.of K)) M.coordinates)
        (M.inclusionOver (algebraBaseMap M.ring K))
        ((fieldRealization K M.rootDatum).root a) := by
  rw [fieldRealization_root, splitTorus.exponentWeightSpace_eq_weightSpace_exponentCharacter]
  rfl

/-- The field-valued fibre with the simple root vectors of the given affine pinning. -/
def fieldPinning : SplitPinning (M.groupOver (algebraBaseMap M.ring K)) where
  isConnectedReductive := M.reductive.isConnectedReductive_algebraMap K
  torus := splitTorus.commGroupScheme _ M.coordinates
  inclusion := M.inclusionOver (algebraBaseMap M.ring K)
  isSplitTorus := isSplitTorus_splitTorus M.coordinates
  isMaximalTorus := by
    let := M.reductive.smooth
    exact splitTorus.isMaximalTorus_baseChangeHom_of_fibrewise
      M.coordinates M.group M.inclusion M.maximal K
  rootIndex := M.rootIndex
  rootDatum := fieldRealization K M.rootDatum
  isRootDatum := M.fibrewiseRootDatum.field K
  isReduced := LocalSplitCell.fieldRealization_isReduced M.fibrewiseRootDatum.isReduced
  base := M.basis.map (fieldRealizationEquiv K M.rootDatum)
  pinning := ⟨fun a => by
    let e : K ≃ₗ[K] splitTorus.exponentWeightSpace M.coordinates
        (M.scalarExtension K).group (M.scalarExtension K).inclusion (M.rootDatum.root a) :=
      (M.scalarExtension K).pinning ⟨a.1, (M.fieldBasis_mem_iff K _).mp a.2⟩
    exact e.trans (LinearEquiv.ofEq _ _ (M.fieldWeightSpace_eq K a.1))⟩

theorem fieldPinning_rootVector (a : (M.fieldPinning K).base.support) :
    (M.fieldPinning K).pinning.rootVector a =
      ((M.scalarExtension K).pinning ⟨a.1, (M.fieldBasis_mem_iff K _).mp a.2⟩ 1).val :=
  rfl

end AffinePinnedModel

namespace SplitPinning

open CoordinateRootDatum

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- An equivalence from the based root datum of a pinning to that of an affine
model realizes the field fibre of the model as the prescribed pinned group. -/
theorem nonempty_fieldPinning_iso (M : AffinePinnedModel.{u}) [Algebra M.ring K]
    (e : RootPairing.Equiv p.rootDatum M.rootDatum)
    (he : ∀ a, a ∈ p.base.support ↔ e.indexEquiv a ∈ M.basis.support) :
    Nonempty ((M.fieldPinning K).Iso p) := by
  let f : RootPairing.Equiv (M.fieldPinning K).rootDatum p.rootDatum :=
    ((fieldRealizationEquiv K M.rootDatum).comp e).symm
  have hf : ∀ a, a ∈ (M.fieldPinning K).base.support ↔ f.indexEquiv a ∈ p.base.support := by
    intro a
    rw [he]
    change _ ↔ e.indexEquiv (e.indexEquiv.symm a) ∈ M.basis.support
    rw [Equiv.apply_symm_apply]
    exact M.fieldBasis_mem_iff K a
  obtain ⟨φ, -, -⟩ := pinnedIsomorphism K _ _ (M.fieldPinning K) p f hf
  exact ⟨φ⟩

variable (R : Type u) [CommRing R] [Algebra R K]

/-- A model over the integers together with a pinned identification after
extension first to `R` and then to `K`. -/
structure IntegralRealization where
  integral : AffinePinnedModel.{u}
  integerRing : integral.ring ≃+* ℤ
  [scalar : Algebra integral.ring R]
  iso : letI : Algebra (integral.scalarExtension R).ring K := inferInstanceAs (Algebra R K)
        ((integral.scalarExtension R).fieldPinning K).Iso p

theorem nonempty_integralRealization : Nonempty (p.IntegralRealization R) := by
  classical
  let : Module.Finite ℤ (characterLattice p.torus) := p.isSplitTorus.finite_characterLattice
  let : Fintype p.rootIndex := Fintype.ofFinite _
  obtain ⟨H, hH, I, _, i, Q, hi, ⟨e⟩, hfield, hQ⟩ :=
    chevalleyIntegralExistence _ _ _ p.rootDatum p.isReduced
  let := hH.isAffineHom
  have hmax := PinnedSimplyConnectedCover.isFibrewiseMaximalTorus_of_field I H i hfield
  have hlines := fun a => pidRootWeightSpace_nonempty_linearEquiv H hH I i hmax Q hQ a
  let M : AffinePinnedModel.{u} :=
    { ring := ULift.{u} ℤ
      group := H
      reductive := hH
      coordinates := I
      inclusion := i
      closed := hi
      maximal := hmax
      rootIndex := p.rootIndex
      rootDatum := Q
      fibrewiseRootDatum := hQ
      rootLines := hlines
      basis := p.base.map e
      pinning := fun a => (Classical.choice (hlines a)).symm }
  let : Algebra M.ring R := AffinePinnedModel.uliftIntAlgebra R
  have he : ∀ a, a ∈ p.base.support ↔ e.indexEquiv a ∈ (p.base.map e).support := by
    intro a
    rw [RootPairing.Base.support_map_eq]
    constructor
    · exact Finset.mem_image_of_mem _
    · intro h
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp h
      exact e.indexEquiv.injective hba ▸ hb
  let : Algebra (M.scalarExtension R).ring K := inferInstanceAs (Algebra R K)
  obtain ⟨φ⟩ := p.nonempty_fieldPinning_iso (M.scalarExtension R) e he
  exact ⟨⟨M, ULift.ringEquiv, φ⟩⟩

namespace IntegralRealization

variable {R p} [IsDomain R] [IsFractionRing R K] (D : p.IntegralRealization R)

local instance : Algebra D.integral.ring R := D.scalar

/-- The integral model using the prescribed pinned identification on the generic fibre. -/
def model : IntegralModel R K G :=
  letI := (D.integral.scalarExtension R).reductive.smooth
  { group := (D.integral.scalarExtension R).group
    genericIso := D.iso.groupIso }

theorem reductive : IsReductive D.model.group :=
  (D.integral.scalarExtension R).reductive

end IntegralRealization

include p in
/-- A split pinning gives a reductive integral model over any domain whose fraction
field is the given field. -/
theorem exists_reductive_integralModel [IsDomain R] [IsFractionRing R K] :
    ∃ N : IntegralModel R K G, IsReductive N.group := by
  obtain ⟨D⟩ := p.nonempty_integralRealization R
  exact ⟨D.model, D.reductive⟩

end SplitPinning

end Langlands.GroupScheme
