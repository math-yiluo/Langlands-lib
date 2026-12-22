import Langlands.Stabilization.Elliptic.AdelicVolumeProof
import Langlands.Stabilization.Elliptic.AdelicVolume
import Langlands.Global.AdelicGroupNormOneFunctorial
import Langlands.Global.AdelicCharacterLog
import Langlands.Global.DiscreteLeftCosetMeasureTransport
import Langlands.TraceFormula.AdelicGroupAutomorphism

/-! # Transport of adelic volumes along isomorphisms of group schemes -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open Global Global.AdelicGroupPoints GroupScheme
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace AdelicVolumeTransport

variable {F : Type} [Field F] [NumberField F] {G H K : GroupScheme (Spec (CommRingCat.of F))}

theorem map_map_apply (f : G ⟶ H) (g : H ⟶ K) (x : AdelicGroupPoints F G) :
    map F H K g (map F G H f x) = map F G K (f ≫ g) x := by
  simp only [map_apply, GroupScheme.affinePointsTarget_apply]
  rw [Category.assoc]
  rfl

theorem map_id_apply (x : AdelicGroupPoints F G) : map F G G (𝟙 G) x = x := by
  simp only [map_apply, GroupScheme.affinePointsTarget_apply]
  exact Category.comp_id x

/-- The adelic points of isomorphic group schemes are isomorphic topological groups. -/
def adelicIso (j : G ≅ H) : AdelicGroupPoints F G ≃ₜ* AdelicGroupPoints F H where
  toFun := map F G H j.hom
  invFun := map F H G j.inv
  left_inv x := by rw [map_map_apply, j.hom_inv_id, map_id_apply]
  right_inv x := by rw [map_map_apply, j.inv_hom_id, map_id_apply]
  map_mul' := map_mul _
  continuous_toFun := (map F G H j.hom).continuous
  continuous_invFun := (map F H G j.inv).continuous

@[simp] theorem adelicIso_apply (j : G ≅ H) (x : AdelicGroupPoints F G) :
    adelicIso j x = map F G H j.hom x := rfl

@[simp] theorem adelicIso_symm_apply (j : G ≅ H) (x : AdelicGroupPoints F H) :
    (adelicIso j).symm x = map F H G j.inv x := rfl

/-- The norm-one subgroups of isomorphic group schemes are isomorphic topological groups. -/
def normOneIso (j : G ≅ H) : normOneSubgroup F G ≃ₜ* normOneSubgroup F H where
  toFun := mapNormOne F G H j.hom
  invFun := mapNormOne F H G j.inv
  left_inv x := Subtype.ext (by
    simp only [mapNormOne_val]
    rw [map_map_apply, j.hom_inv_id, map_id_apply])
  right_inv x := Subtype.ext (by
    simp only [mapNormOne_val]
    rw [map_map_apply, j.inv_hom_id, map_id_apply])
  map_mul' := map_mul _
  continuous_toFun := (mapNormOne F G H j.hom).continuous
  continuous_invFun := (mapNormOne F H G j.inv).continuous

@[simp] theorem normOneIso_val (j : G ≅ H) (x : normOneSubgroup F G) :
    ((normOneIso j x : normOneSubgroup F H) : AdelicGroupPoints F H) = map F G H j.hom x := rfl

/-- Rational characters of isomorphic group schemes correspond by composition. -/
def characterEquiv (j : G ≅ H) : rationalCharacters G ≃+ rationalCharacters H where
  toFun := characterRestrict j.inv
  invFun := characterRestrict j.hom
  left_inv χ := by
    change Additive.ofMul (j.hom ≫ j.inv ≫ Additive.toMul χ) = χ
    rw [j.hom_inv_id_assoc]
    rfl
  right_inv χ := by
    change Additive.ofMul (j.inv ≫ j.hom ≫ Additive.toMul χ) = χ
    rw [j.inv_hom_id_assoc]
    rfl
  map_add' := map_add _

theorem characterRestrict_characterEquiv (j : G ≅ H) (χ : rationalCharacters G) :
    characterRestrict j.hom (characterEquiv j χ) = χ :=
  (characterEquiv j).left_inv χ

theorem affinePointsTarget_inv_hom (j : G ≅ H) (A : CommAlgCat (CommRingCat.of F))
    (x : H.affinePoints A) :
    G.affinePointsTarget j.hom A (H.affinePointsTarget j.inv A x) = x := by
  simp only [GroupScheme.affinePointsTarget_apply]
  rw [Category.assoc]
  change x ≫ (j.inv ≫ j.hom).hom.hom = x
  rw [j.inv_hom_id]
  exact Category.comp_id x

/-- The isomorphism of norm-one subgroups carries rational points onto rational points. -/
theorem map_rationalNormOneSubgroup (j : G ≅ H) :
    (rationalNormOneSubgroup F G).map (normOneIso j).toMonoidHom = rationalNormOneSubgroup F H := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨G.affinePointsTarget j.hom _ x, (mapNormOne_rationalNormOne F G H j.hom x).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨rationalNormOne F G (H.affinePointsTarget j.inv _ x), ⟨_, rfl⟩, ?_⟩
    change mapNormOne F G H j.hom (rationalNormOne F G (H.affinePointsTarget j.inv _ x)) =
      rationalNormOne F H x
    rw [mapNormOne_rationalNormOne, affinePointsTarget_inv_hom]

theorem mem_rationalNormOneSubgroup_iff (j : G ≅ H) (x : normOneSubgroup F G) :
    normOneIso j x ∈ rationalNormOneSubgroup F H ↔ x ∈ rationalNormOneSubgroup F G := by
  rw [← map_rationalNormOneSubgroup j]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have : y = x := (normOneIso j).injective hxy
    exact this ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Transport of an adelic volume datum along an isomorphism of group schemes. -/
def transport (m : AdelicVolume F G) (j : G ≅ H) [IsAffine H.X.left]
    [LocallyOfFiniteType H.X.hom] : AdelicVolume F H where
  full := m.full.map (adelicIso j)
  haar := by
    have := m.affine
    have := m.finiteType
    have := m.haar
    exact ContinuousMulEquiv.isHaarMeasure_map m.full (adelicIso j)
  normOne := m.normOne.map (normOneIso j)
  haarOne := by
    have := m.affine
    have := m.finiteType
    have := m.haarOne
    exact ContinuousMulEquiv.isHaarMeasure_map m.normOne (normOneIso j)
  rank := m.rank
  basis := m.basis.map (characterEquiv j).toIntLinearEquiv
  lift v := adelicIso j (m.lift v)
  continuous := (adelicIso j).continuous.comp m.continuous
  coordinates v i := by
    rw [Module.Basis.map_apply]
    change dualEval F H (characterEquiv j (m.basis i))
      (characterLog F H (map F G H j.hom (m.lift v))) = v i
    rw [characterLog_map]
    change characterLog F G (m.lift v) (characterRestrict j.hom (characterEquiv j (m.basis i))) = v i
    rw [characterRestrict_characterEquiv]
    exact m.coordinates v i
  product := by
    have := m.affine
    have := m.finiteType
    have := m.haarOne
    have hg : Measurable (fun p : (Fin m.rank → ℝ) × normOneSubgroup F G => m.lift p.1 * p.2.val) :=
      ((m.continuous.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).measurable
    have hh : Measurable (fun p : (Fin m.rank → ℝ) × normOneSubgroup F H =>
        adelicIso j (m.lift p.1) * p.2.val) :=
      ((((adelicIso j).continuous.comp m.continuous).comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)).measurable
    have he : Measurable (adelicIso (F := F) j) := (adelicIso j).continuous.measurable
    have hψ : Measurable (normOneIso (F := F) j) := (normOneIso j).continuous.measurable
    rw [m.product, Measure.map_map he hg]
    have hp : (volume : Measure (Fin m.rank → ℝ)).prod (m.normOne.map (normOneIso j)) =
        ((volume : Measure (Fin m.rank → ℝ)).prod m.normOne).map (Prod.map id (normOneIso j)) := by
      rw [← Measure.map_prod_map _ _ measurable_id hψ, Measure.map_id]
    rw [hp, Measure.map_map hh (measurable_id.prodMap hψ)]
    congr 1
    funext p
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, map_mul]
    rfl

@[simp] theorem transport_full (m : AdelicVolume F G) (j : G ≅ H) [IsAffine H.X.left]
    [LocallyOfFiniteType H.X.hom] : (transport m j).full = m.full.map (adelicIso j) := rfl

/-- Transport along an isomorphism preserves the covolume. -/
theorem covolume_transport (m : AdelicVolume F G) (j : G ≅ H) [IsAffine H.X.left]
    [LocallyOfFiniteType H.X.hom] : (transport m j).covolume = m.covolume := by
  have := m.affine
  have := m.finiteType
  have := m.haarOne
  set ψ := normOneIso (F := F) j
  set D := LeftCosetSpace.fundamentalDomain (rationalNormOneSubgroup F G)
    (isDiscrete_rationalNormOneSubgroup F G)
  have hDm : MeasurableSet D := LeftCosetSpace.measurableSet_fundamentalDomain _ _
  have hD'm : MeasurableSet (ψ.symm ⁻¹' D) := ψ.symm.continuous.measurable hDm
  have hD' : IsFundamentalDomain (rationalNormOneSubgroup F H) (ψ.symm ⁻¹' D)
      (m.normOne.map ψ) := by
    refine IsFundamentalDomain.mk' hD'm.nullMeasurableSet fun x => ?_
    obtain ⟨δ, hδ, huniq⟩ := LeftCosetSpace.fundamentalDomain_unique
      (rationalNormOneSubgroup F G) (isDiscrete_rationalNormOneSubgroup F G) (ψ.symm x)
    refine ⟨⟨ψ δ, (mem_rationalNormOneSubgroup_iff j δ).mpr δ.property⟩, ?_, ?_⟩
    · change ψ.symm (ψ δ * x) ∈ D
      rw [map_mul, ψ.symm_apply_apply]
      exact hδ
    · rintro ⟨c, hc⟩ (hcD : ψ.symm (c * x) ∈ D)
      rw [map_mul] at hcD
      have hc' : ψ.symm c ∈ rationalNormOneSubgroup F G := by
        rw [← mem_rationalNormOneSubgroup_iff j, ψ.apply_symm_apply]
        exact hc
      have := huniq ⟨ψ.symm c, hc'⟩ hcD
      apply Subtype.ext
      change c = ψ δ
      rw [← this]
      exact (ψ.apply_symm_apply c).symm
  unfold AdelicVolume.covolume AdelicVolume.quotient
  change (LeftCosetSpace.discreteQuotientMeasure _ _ (m.normOne.map ψ)).real Set.univ =
    (LeftCosetSpace.discreteQuotientMeasure _ _ m.normOne).real Set.univ
  rw [LeftCosetSpace.discreteQuotientMeasure_eq _ _ _ hD']
  unfold LeftCosetSpace.discreteQuotientMeasure
  simp only [measureReal_def, LeftCosetSpace.quotientMeasure_univ]
  have hψ : Measurable ψ := ψ.continuous.measurable
  rw [Measure.map_apply hψ hD'm]
  congr 2
  ext x
  simp
  exact Iff.rfl

/-- Scaling against a transported datum scales the covolume by the same factor. -/
theorem covolume_eq_of_full_eq (m : AdelicVolume F G) (n : AdelicVolume F H) (j : G ≅ H)
    (c : ℝ≥0∞) (h : n.full = c • m.full.map (adelicIso j)) :
    n.covolume = c.toReal * m.covolume := by
  have := n.affine
  have := n.finiteType
  rw [← covolume_transport m j]
  exact AdelicVolumeProof.covolume_eq_smul (transport m j) n c h

end AdelicVolumeTransport

end Langlands.Stabilization.Elliptic

end

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory Global Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {G H : GroupScheme (Spec (CommRingCat.of F))}

namespace AdelicVolume

/-- The continuous isomorphism of adelic points induced by an isomorphism of group schemes. -/
def adelicIso (κ : G ≅ H) : AdelicGroupPoints F G ≃ₜ* AdelicGroupPoints F H where
  toFun := map F G H κ.hom
  invFun := map F H G κ.inv
  left_inv x := by
    rw [TraceFormula.AdelicGroupAutomorphism.map_comp_apply, κ.hom_inv_id,
      TraceFormula.AdelicGroupAutomorphism.map_id_apply]
  right_inv x := by
    rw [TraceFormula.AdelicGroupAutomorphism.map_comp_apply, κ.inv_hom_id,
      TraceFormula.AdelicGroupAutomorphism.map_id_apply]
  map_mul' := map_mul (map F G H κ.hom)
  continuous_toFun := (map F G H κ.hom).continuous
  continuous_invFun := (map F H G κ.inv).continuous

@[simp] theorem adelicIso_apply (κ : G ≅ H) (x : AdelicGroupPoints F G) :
    adelicIso κ x = map F G H κ.hom x := rfl

/-- The restriction of `adelicIso` to the norm-one subgroups. -/
def normOneIso (κ : G ≅ H) : normOneSubgroup F G ≃ₜ* normOneSubgroup F H where
  toFun := mapNormOne F G H κ.hom
  invFun := mapNormOne F H G κ.inv
  left_inv x := Subtype.ext ((adelicIso κ).symm_apply_apply (x : AdelicGroupPoints F G))
  right_inv x := Subtype.ext ((adelicIso κ).apply_symm_apply (x : AdelicGroupPoints F H))
  map_mul' := map_mul (mapNormOne F G H κ.hom)
  continuous_toFun := (mapNormOne F G H κ.hom).continuous
  continuous_invFun := (mapNormOne F H G κ.inv).continuous

@[simp] theorem normOneIso_val (κ : G ≅ H) (x : normOneSubgroup F G) :
    (normOneIso κ x : AdelicGroupPoints F H) = map F G H κ.hom x := rfl

theorem normOneIso_mem_iff (κ : G ≅ H) (x : normOneSubgroup F G) :
    normOneIso κ x ∈ rationalNormOneSubgroup F H ↔ x ∈ rationalNormOneSubgroup F G := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨H.affinePointsTarget κ.inv (CommAlgCat.of F F) y, ?_⟩
    have h := mapNormOne_rationalNormOne F H G κ.inv y
    rw [hy] at h
    rw [← h]
    exact (normOneIso κ).symm_apply_apply x
  · rintro ⟨y, rfl⟩
    exact ⟨G.affinePointsTarget κ.hom (CommAlgCat.of F F) y,
      (mapNormOne_rationalNormOne F G H κ.hom y).symm⟩

/-- Rational characters correspond under an isomorphism of group schemes. -/
def characterIso (κ : G ≅ H) :
    GroupScheme.rationalCharacters G ≃+ GroupScheme.rationalCharacters H where
  toFun := GroupScheme.characterRestrict κ.inv
  invFun := GroupScheme.characterRestrict κ.hom
  left_inv χ := by
    change ((GroupScheme.characterRestrict κ.hom).comp
      (GroupScheme.characterRestrict κ.inv)) χ = χ
    rw [← GroupScheme.characterRestrict_comp, κ.hom_inv_id, GroupScheme.characterRestrict_id]
    rfl
  right_inv χ := by
    change ((GroupScheme.characterRestrict κ.inv).comp
      (GroupScheme.characterRestrict κ.hom)) χ = χ
    rw [← GroupScheme.characterRestrict_comp, κ.inv_hom_id, GroupScheme.characterRestrict_id]
    rfl
  map_add' := map_add _

/-- Transport of an adelic volume along an isomorphism of group schemes. -/
def transport (m : AdelicVolume F G) (κ : G ≅ H) [IsAffine H.X.left]
    [LocallyOfFiniteType H.X.hom] : AdelicVolume F H where
  full := m.full.map (adelicIso κ)
  haar := by
    let := m.affine
    let := m.finiteType
    have := m.haar
    exact (adelicIso κ).isHaarMeasure_map m.full
  normOne := m.normOne.map (normOneIso κ)
  haarOne := by
    let := m.affine
    let := m.finiteType
    have := m.haarOne
    exact (normOneIso κ).isHaarMeasure_map m.normOne
  rank := m.rank
  basis := m.basis.map (characterIso κ).toIntLinearEquiv
  lift v := adelicIso κ (m.lift v)
  continuous := (adelicIso κ).continuous.comp m.continuous
  coordinates v i := by
    have h := m.coordinates v i
    rw [adelicIso_apply, characterLog_map, Module.Basis.map_apply]
    change (characterLog F G (m.lift v))
      (GroupScheme.characterRestrict κ.hom ((characterIso κ) (m.basis i))) = v i
    rw [show GroupScheme.characterRestrict κ.hom ((characterIso κ) (m.basis i)) = m.basis i from
      (characterIso κ).left_inv (m.basis i)]
    exact h
  product := by
    let := m.affine
    let := m.finiteType
    have := m.haarOne
    have hψ : Measurable (normOneIso κ) := (normOneIso κ).continuous.measurable
    have hφ : Measurable (adelicIso κ) := (adelicIso κ).continuous.measurable
    have hprod : (volume : Measure (Fin m.rank → ℝ)).prod (m.normOne.map (normOneIso κ)) =
        ((volume : Measure (Fin m.rank → ℝ)).prod m.normOne).map (Prod.map id (normOneIso κ)) := by
      have h := Measure.map_prod_map (volume : Measure (Fin m.rank → ℝ)) m.normOne measurable_id hψ
      rwa [Measure.map_id] at h
    have hG : Measurable (fun p : (Fin m.rank → ℝ) × normOneSubgroup F G =>
        m.lift p.1 * (p.2 : AdelicGroupPoints F G)) :=
      ((m.continuous.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).measurable
    have hH : Measurable (fun p : (Fin m.rank → ℝ) × normOneSubgroup F H =>
        adelicIso κ (m.lift p.1) * (p.2 : AdelicGroupPoints F H)) :=
      ((((adelicIso κ).continuous.comp m.continuous).comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)).measurable
    change m.full.map (adelicIso κ) = _
    rw [hprod, Measure.map_map hH (measurable_id.prodMap hψ), m.product, Measure.map_map hφ hG]
    congr 1
    funext p
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, map_mul, normOneIso_val]
    rfl

@[simp] theorem transport_full (m : AdelicVolume F G) (κ : G ≅ H) [IsAffine H.X.left]
    [LocallyOfFiniteType H.X.hom] : (m.transport κ).full = m.full.map (adelicIso κ) := rfl

/-- Transport along an isomorphism of group schemes preserves the covolume. -/
theorem transport_covolume (m : AdelicVolume F G) (κ : G ≅ H) [IsAffine H.X.left]
    [LocallyOfFiniteType H.X.hom] : (m.transport κ).covolume = m.covolume := by
  let := m.affine
  let := m.finiteType
  have := m.haarOne
  have := (normOneIso κ).isHaarMeasure_map m.normOne
  have hmp := LeftCosetSpace.measurePreserving_discreteQuotientMeasure (normOneIso κ)
    (rationalNormOneSubgroup F G) (rationalNormOneSubgroup F H) (normOneIso_mem_iff κ)
    (isDiscrete_rationalNormOneSubgroup F G) (isDiscrete_rationalNormOneSubgroup F H)
    m.normOne (m.normOne.map (normOneIso κ)) ⟨(normOneIso κ).continuous.measurable, rfl⟩
  unfold AdelicVolume.covolume AdelicVolume.quotient
  change (LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F H)
      (isDiscrete_rationalNormOneSubgroup F H) (m.normOne.map (normOneIso κ))).real Set.univ =
    (LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
      (isDiscrete_rationalNormOneSubgroup F G) m.normOne).real Set.univ
  rw [← hmp.map_eq, measureReal_def, measureReal_def,
    Measure.map_apply hmp.measurable MeasurableSet.univ, Set.preimage_univ]

end AdelicVolume

end Langlands.Stabilization.Elliptic
