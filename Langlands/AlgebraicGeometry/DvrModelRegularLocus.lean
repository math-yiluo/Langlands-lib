import Langlands.AlgebraicGeometry.CurveModelNormalizationStalks
import Langlands.AlgebraicGeometry.FlatModelDimension
import Langlands.CommutativeAlgebra.SurfaceDivisorRegularity

/-! # The finite singular locus of a normal model of a curve -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Langlands.AlgebraicGeometry

variable {X C : Scheme.{u}}

/-- Every singular point of a locally Noetherian normal scheme of dimension at most two is
closed. In codimension at most one its local rings are fields or DVRs. -/
theorem isClosed_singleton_of_singular_normal_surface [IsLocallyNoetherian X] [IsNormal X]
    (hdim : topologicalKrullDim X ≤ 2) (x : X) (hx : ¬IsRegularLocalRing (X.presheaf.stalk x)) :
    IsClosed ({x} : Set X) := by
  have hbound (z : X) : Order.coheight z ≤ 2 := by
    have h := (ringKrullDim_stalk_le_topologicalKrullDim z).trans hdim
    rw [ringKrullDim_stalk_eq_coheight] at h
    exact WithBot.coe_le_coe.mp h
  have he : closure ({x} : Set X) = {x} := by
    refine le_antisymm (fun y hy => ?_) subset_closure
    by_contra hne
    have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
    have hlt : y < x := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hxy)
      (fun hyx => hne ((Scheme.le_iff_specializes.mp hyx).antisymm hxy).eq)
    have h : (Order.coheight x : WithBot ℕ∞) + 1 ≤ 2 := by
      exact WithBot.coe_le_coe.mpr ((Order.coheight_add_one_le hlt).trans (hbound y))
    have hd : ringKrullDim (X.presheaf.stalk x) ≤ 1 := by
      rw [ringKrullDim_stalk_eq_coheight]
      apply ENat.WithBot.add_le_add_one_right_iff.mp
      simpa only [one_add_one_eq_two] using h
    let A := X.presheaf.stalk x
    have : IsIntegrallyClosed A := IsNormal.stalk_normal x
    by_cases hfield : IsField A
    · let := hfield.toField
      exact hx (inferInstanceAs (IsRegularLocalRing A))
    · have := discreteValuationRing_of_normal_dim_le_one hd hfield
      exact hx (inferInstanceAs (IsRegularLocalRing A))
  rw [← he]
  exact isClosed_closure

section Dvr

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {p : X ⟶ Spec (.of R)} [Flat p] [LocallyOfFiniteType p]
  {c : C ⟶ Spec (.of K)} [Smooth c] {i : C ⟶ X}

set_option backward.isDefEq.respectTransparency.types false in
private theorem finite_preimage_singularPoints [IsIntegral X] [IsNormal X]
    (hi : IsPullback i c p (Spec.algebraMap R K)) (hdim : topologicalKrullDim X ≤ 2)
    {A : CommRingCat.{u}} (j : Spec A ⟶ X) (hj : IsOpenImmersion j) :
    (j ⁻¹' {x : X | ¬IsRegularLocalRing (X.presheaf.stalk x)}).Finite := by
  cases isEmpty_or_nonempty (Spec A : Scheme.{u}) with
  | inl h => exact Set.toFinite _
  | inr h =>
    have : IsIntegral (Spec A) := isIntegral_of_isOpenImmersion j
    have : IsDomain A := (affine_isIntegral_iff A).mp ‹_›
    let φ := Spec.preimage (j ≫ p)
    let : Algebra R A := φ.hom.toAlgebra
    have hφ : Spec.map φ = j ≫ p := Spec.map_preimage _
    have : Algebra.FiniteType R A := RingHom.finiteType_algebraMap.mp
      (HasRingHomProperty.Spec_iff.mp (show LocallyOfFiniteType (Spec.map φ) from hφ ▸ inferInstance))
    have : Module.Flat R A := RingHom.flat_algebraMap_iff.mp
      (Flat.SpecMap_iff.mp (show Flat (Spec.map φ) from hφ ▸ inferInstance))
    have hiso (q : Spec A) : IsIso (j.stalkMap q) := (IsOpenImmersion.iff_isIso_stalkMap.mp ‹_›).2 q
    have : IsIntegrallyClosed A := by
      apply IsIntegrallyClosed.of_forall_localization_maximal
      intro m hm
      let q : PrimeSpectrum A := ⟨m, hm.isPrime⟩
      have hn := IsNormal.stalk_normal (j q)
      exact hn.of_equiv ((asIso (j.stalkMap q)).commRingCatIsoToRingEquiv.trans
        (Spec.stalkIso A q).commRingCatIsoToRingEquiv)
    have hd : ringKrullDim A ≤ 2 := by
      rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      exact (j.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _).le.trans
        ((topologicalKrullDim_subspace_le X _).trans hdim)
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    apply (Langlands.CommutativeAlgebra.finite_singularPoints_closedFibre_dvr R A hϖ hd).subset
    intro q hsing
    have hc : p (j q) = IsLocalRing.closedPoint R := by
      by_contra h
      exact hsing (isRegularLocalRing_stalk_of_ne_closedPoint hi _ h)
    have hcomap : PrimeSpectrum.comap (algebraMap R A) q = IsLocalRing.closedPoint R := by
      change (Spec.map φ) q = _
      rw [hφ]
      exact hc
    refine ⟨?_, fun hr => hsing ?_⟩
    · change ϖ ∈ (PrimeSpectrum.comap (algebraMap R A) q).asIdeal
      rw [hcomap]
      change ϖ ∈ IsLocalRing.maximalIdeal R
      rw [hϖ.maximalIdeal_eq]
      exact Ideal.subset_span (by simp)
    · exact IsRegularLocalRing.of_ringEquiv ((Spec.stalkIso A q).symm.commRingCatIsoToRingEquiv.trans
        (asIso (j.stalkMap q)).symm.commRingCatIsoToRingEquiv)

set_option backward.isDefEq.respectTransparency.types false in
/-- A quasi-compact normal integral flat model of dimension at most two with smooth
generic fibre has only finitely many singular points. -/
theorem finite_singularPoints_dvr_model [IsIntegral X] [IsNormal X] [CompactSpace X]
    (hi : IsPullback i c p (Spec.algebraMap R K)) (hdim : topologicalKrullDim X ≤ 2) :
    {x : X | ¬IsRegularLocalRing (X.presheaf.stalk x)}.Finite := by
  let U := X.affineCover.finiteSubcover
  let Z := {x : X | ¬IsRegularLocalRing (X.presheaf.stalk x)}
  let E (a : U.I₀) := U.f a '' ((U.f a) ⁻¹' Z)
  have hfin (a : U.I₀) : (E a).Finite := by
    have : IsOpenImmersion (U.f a) := inferInstance
    exact (finite_preimage_singularPoints hi hdim (U.f a) ‹IsOpenImmersion (U.f a)›).image (U.f a)
  refine (Set.finite_iUnion hfin).subset fun x hx => ?_
  obtain ⟨a, y, hy⟩ := U.exists_eq x
  exact Set.mem_iUnion.mpr ⟨a, y, show U.f a y ∈ Z from hy.symm ▸ hx, hy⟩

/-- The regular locus of a quasi-compact normal integral flat DVR model with smooth
generic fibre of dimension at most one, as an open subscheme of the original model. -/
def dvrModelRegularLocus [IsIntegral X] [IsNormal X] [CompactSpace X] [Nonempty C]
    (hi : IsPullback i c p (Spec.algebraMap R K)) (hd : topologicalKrullDim C ≤ 1) : X.Opens := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have hdim : topologicalKrullDim X ≤ 2 := topologicalKrullDim_le_succ_of_flat_dvr_model p hi 1 hd
  refine ⟨{x : X | IsRegularLocalRing (X.presheaf.stalk x)}, ?_⟩
  rw [← isClosed_compl_iff]
  let Z := {x : X | ¬IsRegularLocalRing (X.presheaf.stalk x)}
  have heq : Z = ⋃ x ∈ Z, ({x} : Set X) := by ext; simp
  change IsClosed Z
  rw [heq]
  exact (finite_singularPoints_dvr_model hi hdim).isClosed_biUnion
    (fun x hx => isClosed_singleton_of_singular_normal_surface hdim x hx)

@[simp] theorem mem_dvrModelRegularLocus [IsIntegral X] [IsNormal X] [CompactSpace X] [Nonempty C]
    (hi : IsPullback i c p (Spec.algebraMap R K)) (hd : topologicalKrullDim C ≤ 1) (x : X) :
    x ∈ dvrModelRegularLocus hi hd ↔ IsRegularLocalRing (X.presheaf.stalk x) := Iff.rfl

end Dvr

end Langlands.AlgebraicGeometry
