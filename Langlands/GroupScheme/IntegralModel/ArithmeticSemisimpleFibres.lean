import Langlands.GroupScheme.IntegralModel.ArithmeticReductiveSpreading
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction
import Langlands.GroupScheme.Reductive.GenericSpreadingProof
import Langlands.GroupScheme.Reductive.IdentityComponentSemisimpleLocusProof
import Langlands.GroupScheme.Reductive.FibreLocusComparisons
import Langlands.Global.IntegralModelCompletions

/-! # Semisimple reduction for arithmetic models -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel.ArithmeticSpreading

open Global IntegralModelCompletions

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

attribute [local instance] fibreLocus_smooth_pullback fibreLocus_affine_pullback

private theorem semisimple_open {R F : Type u} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel R F G) (hM : M.IsSmooth) (hG : IsSemisimple G)
    (hfield : ∀ (k : Type u) [Field k] [Algebra R k],
      IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap R k)).obj M.group)) :
    ∃ r : R, r ≠ 0 ∧ ∀ (k : Type u) [Field k] [Algebra R k], algebraMap R k r ≠ 0 →
      IsSemisimple ((GroupScheme.baseChange (Spec.algebraMap R k)).obj M.group) := by
  let : Smooth M.group.X.hom := hM
  let : ConnectedSpace ((GroupScheme.baseChange (Spec.algebraMap R F)).obj M.group).X.left :=
    (hfield F).connectedSpace
  have hη : (Spec.algebraMap R F) (IsLocalRing.closedPoint F) ∈
      identityComponentSemisimpleLocus M.group :=
    (fieldIdentityComponentSemisimple_iff_mem_locus M.group (Spec.algebraMap R F)).mp
      ((hG.of_iso M.genericIso).of_iso (IdentityComponent.connectedIso _))
  have hopen : IsOpen (identityComponentSemisimpleLocus M.group) :=
    identityComponentSemisimpleLocusOpen _ M.group
  obtain ⟨_, ⟨r, rfl⟩, hr, hr'⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp
    (hopen.mem_nhds hη)
  have hr0 : r ≠ 0 := fun h => (fieldPoint_mem_basicOpen_iff r).mp hr (by rw [h, map_zero])
  refine ⟨r, hr0, ?_⟩
  intro k _ _ hk
  let : ConnectedSpace ((GroupScheme.baseChange (Spec.algebraMap R k)).obj M.group).X.left :=
    (hfield k).connectedSpace
  have hs := (fieldIdentityComponentSemisimple_iff_mem_locus M.group (Spec.algebraMap R k)).mpr
    (hr' ((fieldPoint_mem_basicOpen_iff r).mpr hk))
  exact hs.of_iso (IdentityComponent.connectedIso _).symm

private theorem semisimple_composite {R A : Type u} [CommRing R] [CommRing A]
    (φ : R →+* A) (G : GroupScheme (Spec (CommRingCat.of R))) (r : R)
    (hr : IsUnit (φ r))
    (h : ∀ (k : Type u) [Field k] [Algebra R k], algebraMap R k r ≠ 0 →
      IsSemisimple ((GroupScheme.baseChange (Spec.algebraMap R k)).obj G))
    (k : Type u) [Field k] [Algebra A k] :
    IsSemisimple ((GroupScheme.baseChange (Spec.algebraMap A k)).obj
      ((GroupScheme.baseChange (Spec.map (CommRingCat.ofHom φ))).obj G)) := by
  let : Algebra R k := ((algebraMap A k).comp φ).toAlgebra
  have hg := h k (show algebraMap R k r ≠ 0 from (hr.map (algebraMap A k)).ne_zero)
  have he : Spec.algebraMap R k = Spec.algebraMap A k ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [← Spec.map_comp]
    rfl
  rw [he] at hg
  exact hg.of_iso (baseChangeCompIso (Spec.map (CommRingCat.ofHom φ))
    (Spec.algebraMap A k) G).symm

variable {F : Type u} [Field F] [NumberField F]

private theorem eventually_isUnit_integerMap (S : Finset (FinitePlace F))
    (r : (S : Set (FinitePlace F)).integer F) (hr : r ≠ 0) :
    ∀ᶠ v in cofinite, ∀ h : v ∉ S, IsUnit (integerMap F S ⟨v,h⟩ r) := by
  filter_upwards [(diagonal F (r.val⁻¹)).2.property] with v hv h
  refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap F (FiniteCompletion F v) r.val⁻¹, hv⟩, ?_⟩
  apply Subtype.ext
  change algebraMap F (FiniteCompletion F v) r.val * algebraMap F (FiniteCompletion F v) r.val⁻¹ = 1
  rw [← map_mul, mul_inv_cancel₀ (fun h => hr (Subtype.ext h)), map_one]

/-- A smooth model whose fibres over fields are connected reductive has
semisimple completed special fibres almost everywhere if its generic group is semisimple. -/
theorem ReductiveModelData.eventually_semisimple {G : GroupScheme (Spec (CommRingCat.of F))}
    (D : ReductiveModelData F G) (hG : IsSemisimple G) :
    ∀ᶠ v in cofinite, ∀ h : v ∉ D.places,
      IsSemisimple (IntegralModelCompletions.model F D.places ⟨v,h⟩ D.model).specialFibre := by
  obtain ⟨r, hr, hs⟩ := semisimple_open D.model D.reductive.smooth hG D.fieldReductive
  filter_upwards [eventually_isUnit_integerMap D.places r hr] with v hv h
  let M := IntegralModelCompletions.model F D.places ⟨v,h⟩ D.model
  apply IsSemisimple.of_iso M.specialFibreAlgebraBaseIso.symm
  exact semisimple_composite (integerMap F D.places ⟨v,h⟩) D.model.group r (hv h) hs
    (IsLocalRing.ResidueField (v.adicCompletionIntegers F))

end Langlands.GroupScheme.IntegralModel.ArithmeticSpreading
