import Langlands.Global.AdelicEisensteinParabolicRangeTransport
import Langlands.Global.AdelicNormOneCuspidalSeparationStatement
import Langlands.Global.AdelicRadicalQuotientProjection
import Langlands.Global.GeneralLinearStandardFamilyBlockHeights
import Langlands.GroupScheme.Absolute.SolvableMaximalTorusSemidirectOfSection
import Langlands.GroupScheme.Rational.AffineWeilParabolicRadicalTransportProof
import Langlands.GroupScheme.Rational.EndpointReductions

/-! # Cuspidality of block slices of a standard Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearStandardFamily

open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear AdelicGroupPoints
  AdelicSubgroupPoints GeneralLinearGroupPoints AdelicBlockDeterminantCharacter
  Langlands.Automorphic.GroupSchemeFunctions
open Langlands.GeneralLinear (BlockShape)

variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)

local notation "𝕜" => CommRingCat.of F
local notation "M" => StandardParabolicFamily.M (family F n) (blockIndex F n B)
local notation "Gᵢ" i => groupScheme (Fin (B.size i)) 𝕜

private local instance (d : ℕ) : IsAffine (groupScheme (Fin d) 𝕜).X.left :=
  isAffine_groupScheme (Fin d) _

private local instance (d : ℕ) : LocallyOfFiniteType (groupScheme (Fin d) 𝕜).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin d)).smooth
  inferInstance

/-- Inclusion of a single block into the standard Levi. -/
def blockLeviBlockInclusion (i : Fin B.length) : (Gᵢ i) ⟶ M :=
  blockInclusionHom B 𝕜 i ≫ (leviIso F B).inv

private abbrev projection (i : Fin B.length) : M ⟶ Gᵢ i :=
  (leviIso F B).hom ≫ blockProjectionHom B 𝕜 i

omit [NumberField F] in
private theorem blockLeviBlockInclusion_projection (i : Fin B.length) :
    blockLeviBlockInclusion F B i ≫ projection F B i = 𝟙 (Gᵢ i) := by
  rw [blockLeviBlockInclusion, projection, Category.assoc, Iso.inv_hom_id_assoc]
  apply hom_ext_points
  intro T x
  apply (pointsEquiv (Fin (B.size i)) 𝕜 T).injective
  simp only [Grp.comp_hom_hom, ← Category.assoc, Grp.id_hom_hom, Category.comp_id,
    pointsEquiv_blockProjectionHom, blockLeviPointsEquiv_blockInclusionHom, Pi.mulSingle_eq_same]

omit [NumberField F] in
private theorem blockLeviBlockInclusion_closed (i : Fin B.length) :
    IsClosedSubgroup (blockLeviBlockInclusion F B i) :=
  IsClosedSubgroup.of_comp_eq_id _ _ (blockLeviBlockInclusion_projection F B i)

omit [NumberField F] in
private theorem comp_projection_ne {i j : Fin B.length} (hji : j ≠ i)
    {T : Over (Spec 𝕜)} (x : T ⟶ (Gᵢ i).X) :
    x ≫ (blockLeviBlockInclusion F B i ≫ projection F B j).hom.hom = 1 := by
  rw [blockLeviBlockInclusion, projection, Category.assoc, Iso.inv_hom_id_assoc]
  apply (pointsEquiv (Fin (B.size j)) 𝕜 T).injective
  simp only [Grp.comp_hom_hom, ← Category.assoc, pointsEquiv_blockProjectionHom,
    blockLeviPointsEquiv_blockInclusionHom, Pi.mulSingle_eq_of_ne hji, map_one]

omit [NumberField F] in
private theorem point_eq_of_projection_eq {T : Over (Spec 𝕜)} {x y : T ⟶ (M).X}
    (h : ∀ j, x ≫ (projection F B j).hom.hom = y ≫ (projection F B j).hom.hom) :
    x = y := by
  apply (cancel_mono (leviIso F B).hom.hom.hom).mp
  apply (blockLeviPointsEquiv B 𝕜 T).injective
  funext j
  rw [← pointsEquiv_blockProjectionHom, ← pointsEquiv_blockProjectionHom]
  exact congrArg (pointsEquiv (Fin (B.size j)) 𝕜 T)
    (by simpa only [projection, Grp.comp_hom_hom, Category.assoc] using h j)

omit [NumberField F] in
private theorem range_comp_blockLeviBlockInclusion_eq_unipotent {i : Fin B.length}
    (χ : (Gm (Spec 𝕜)).toGrp ⟶ Gᵢ i)
    {U : GroupScheme (Spec 𝕜)} (r : U ⟶ Gᵢ i)
    (hr : SubgroupFunctor.range r = Dynamic.unipotent χ) :
    SubgroupFunctor.range (r ≫ blockLeviBlockInclusion F B i) =
      Dynamic.unipotent (χ ≫ blockLeviBlockInclusion F B i) := by
  let e := blockLeviBlockInclusion F B i
  apply le_antisymm
  · intro T x hx
    obtain ⟨u, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [Grp.comp_hom_hom, ← Category.assoc]
    apply Dynamic.unipotent_le_comap χ e T
    rw [← hr]
    exact SubgroupFunctor.mem_range.mpr ⟨u, rfl⟩
  · intro T x hx
    have hproj j := Dynamic.unipotent_le_comap (χ ≫ e) (projection F B j) T hx
    have hi := hproj i
    change x ≫ (projection F B i).hom.hom ∈
      (Dynamic.unipotent ((χ ≫ blockLeviBlockInclusion F B i) ≫ projection F B i)).carrier T at hi
    rw [Category.assoc, blockLeviBlockInclusion_projection, Category.comp_id, ← hr] at hi
    obtain ⟨u, hu⟩ := SubgroupFunctor.mem_range.mp hi
    refine SubgroupFunctor.mem_range.mpr ⟨u, point_eq_of_projection_eq F B ?_⟩
    intro j
    have hcomp : (u ≫ (r ≫ e).hom.hom) ≫ (projection F B j).hom.hom =
        (u ≫ r.hom.hom) ≫ (e ≫ projection F B j).hom.hom := by
      simp only [Grp.comp_hom_hom, Category.assoc]
    rw [hcomp]
    by_cases hji : j = i
    · subst j
      change (u ≫ r.hom.hom) ≫ (blockLeviBlockInclusion F B i ≫
        projection F B i).hom.hom = _
      rw [blockLeviBlockInclusion_projection, Grp.id_hom_hom, Category.comp_id]
      exact hu
    · have htriv : (χ ≫ e) ≫ projection F B j = Dynamic.trivialCocharacter (Gᵢ j) := by
        apply hom_ext_points
        intro X z
        rw [Dynamic.comp_trivialCocharacter]
        simpa only [Category.assoc, Grp.comp_hom_hom] using
          comp_projection_ne F B hji (z ≫ χ.hom.hom)
      have hj := hproj j
      rw [SubgroupFunctor.mem_comap, htriv, Dynamic.unipotent_trivialCocharacter,
        SubgroupFunctor.bot_carrier, Subgroup.mem_bot] at hj
      exact (comp_projection_ne F B hji (u ≫ r.hom.hom)).trans hj.symm

private theorem subgroupConstantTerm_slice
    {H U L : GroupScheme (Spec 𝕜)} [IsAffine H.X.left] [IsAffine U.X.left] [IsAffine L.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType L.X.hom]
    (k : U ⟶ H) (e : H ⟶ L) [IsClosedImmersion k.hom.hom.left]
    [IsClosedImmersion (k ≫ e).hom.hom.left]
    (hs : Smooth U.X.hom) (hc : ConnectedSpace U.X.left) (hu : IsUnipotent U)
    {f : AdelicGroupPoints F L → ℂ} (hf : Continuous f)
    (hInv : IsLeftInvariantUnder F L (AdelicGroupPoints.rationalSubgroup F L) f)
    (x : AdelicGroupPoints F H) (m : AdelicGroupPoints F L) :
    subgroupConstantTerm F k (fun a => f (map F H L e a * m)) x =
      subgroupConstantTerm F (k ≫ e) f (map F H L e x * m) := by
  let j := k ≫ e
  let QH := AdelicSubgroupPoints.RationalQuotient F H (SubgroupFunctor.range k)
  let QL := AdelicSubgroupPoints.RationalQuotient F L (SubgroupFunctor.range j)
  let AH := adelicPoints F H (SubgroupFunctor.range k)
  let AL := adelicPoints F L (SubgroupFunctor.range j)
  let ΔH := AdelicSubgroupPoints.rationalSubgroup F H (SubgroupFunctor.range k)
  let ΔL := AdelicSubgroupPoints.rationalSubgroup F L (SubgroupFunctor.range j)
  let : IsClosed (AH : Set (AdelicGroupPoints F H)) := isClosed_adelicPoints_range F H k
  let : IsClosed (AL : Set (AdelicGroupPoints F L)) := isClosed_adelicPoints_range F L j
  let μH := normalizedRationalQuotientHaarMeasure F H (SubgroupFunctor.range k)
  let μL := normalizedRationalQuotientHaarMeasure F L (SubgroupFunctor.range j)
  let : BorelSpace QH := rationalQuotientBorelSpace F H (SubgroupFunctor.range k)
  let : BorelSpace QL := rationalQuotientBorelSpace F L (SubgroupFunctor.range j)
  let : CompactSpace QH := compactSpace_rationalQuotient_range_unipotent F k hs hc hu
  let : CompactSpace QL := compactSpace_rationalQuotient_range_unipotent F j hs hc hu
  have hId (u : AdelicGroupPoints F U) : map F U U (𝟙 U) u = u := by
    simp [map_apply, GroupScheme.affinePointsTarget_apply]
  let p := radicalQuotientProjection j k (𝟙 U)
  have hp : MeasurePreserving p μL μH :=
    measurePreserving_radicalQuotientProjection j k (𝟙 U) (fun u => ⟨u, hId u⟩)
  let ψ : QH → ℂ := LeftCosetSpace.lift ΔH
    (fun u : AH => f (map F H L e (u.val * x) * m)) (fun q u => by
      have hq : q.val.val ∈ AdelicGroupPoints.rationalSubgroup F H :=
        rationalImage_le_rationalSubgroup k ((mem_rationalSubgroup_range_iff k q.val).mp q.property)
      obtain ⟨z, hz⟩ := hq
      change f (map F H L e ((q.val.val * u.val) * x) * m) = _
      rw [← hz]
      simp only [map_mul, map_rational, mul_assoc]
      exact hInv _ ⟨_, rfl⟩ _)
  have hψ : Continuous ψ := (LeftCosetSpace.continuous_iff ΔH).mpr
    (hf.comp (((map F H L e).continuous.comp (continuous_subtype_val.mul continuous_const)).mul
      continuous_const))
  change (∫ q : QH, f (map F H L e ((q.out : AH).val * x) * m) ∂μH) =
    ∫ q : QL, f ((q.out : AL).val * (map F H L e x * m)) ∂μL
  calc
    _ = ∫ q : QH, ψ q ∂μH := integral_congr_ae (ae_of_all _ fun q =>
      congrArg ψ (Quotient.out_eq q))
    _ = ∫ q : QL, ψ (p q) ∂μL := by
      rw [← hp.map_eq]
      exact integral_map hp.measurable.aemeasurable hψ.aestronglyMeasurable
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      obtain ⟨u, hu⟩ := adelicRangeMap_surjective F j q.out
      have hq : LeftCosetSpace.mk ΔL (adelicRangeMap F j u) = q :=
        hu ▸ Quotient.out_eq q
      have hleft : ψ (p q) = f (map F H L e (map F U H k u * x) * m) := by
        rw [← hq]
        change ψ (radicalQuotientProjection j k (𝟙 U)
          (LeftCosetSpace.mk ΔL (adelicRangeMap F j u))) = _
        rw [radicalQuotientProjection_mk, adelicRangeProjection_apply, hId]
        rfl
      change ψ (p q) = f ((q.out : AL).val * (map F H L e x * m))
      rw [hleft, ← hu]
      change _ = f (map F U L (k ≫ e) u * (map F H L e x * m))
      rw [map_comp_apply_of_hom, map_mul, mul_assoc]

/-- Every one-block slice of a continuous rational-invariant cuspidal function
on the standard Levi is cuspidal. -/
def AdelicBlockLeviSliceCuspidalityStatement : Prop :=
  ∀ (f : AdelicGroupPoints F M → ℂ), Continuous f →
    IsLeftInvariantUnder F M (AdelicGroupPoints.rationalSubgroup F M) f →
    HasZeroProperParabolicConstantTerms f →
    ∀ (i : Fin B.length) (m : AdelicGroupPoints F M),
      HasZeroProperParabolicConstantTerms
        (fun x => f (map F (Gᵢ i) M (blockLeviBlockInclusion F B i) x * m))

theorem adelicBlockLeviSliceCuspidality : AdelicBlockLeviSliceCuspidalityStatement F B := by
  intro f hf hInv hCusp i m P U p r _ _ hp hr hProper
  let e := blockLeviBlockInclusion F B i
  let k := r ≫ p
  let j := k ≫ e
  let hG := isConnectedReductive_generalLinear F (Fin (B.size i))
  let hM := ((family F n).isCompatible (blockIndex F n B)).levi.isConnectedReductive
  obtain ⟨χ, hχ⟩ := AffineWeilParabolicRadicalTransport.exists_isRepresentedBy_parabolic hG hp
  let χ' := χ ≫ e
  let p' := Dynamic.Affine.parabolicHom χ'
  have hP' : (Dynamic.parabolic χ').IsRepresentedBy p' :=
    Dynamic.Affine.isRepresentedBy_parabolicHom χ'
  have hClosed : IsClosedSubgroup j := (hr.1.isClosedSubgroup.comp hp.isClosedSubgroup).comp
    (blockLeviBlockInclusion_closed F B i)
  let : IsClosedImmersion j.hom.hom.left := hClosed
  have hU' : (Dynamic.unipotent χ').IsRepresentedBy j :=
    ⟨Over.mono_of_mono_left _, range_comp_blockLeviBlockInclusion_eq_unipotent F B χ k
      (Dynamic.range_comp_radical_eq_unipotent_of_reductive hG χ p hχ r hr.1)⟩
  let r' := Dynamic.unipotentToParabolic hP' hU'
  have hr' : r' ≫ p' = j := Dynamic.unipotentToParabolic_comp hP' hU'
  have hRep : (Dynamic.unipotent χ').IsRepresentedBy (r' ≫ p') := hr'.symm ▸ hU'
  have hProper' : SubgroupFunctor.range p' ≠ ⊤ := by
    intro htop
    apply hProper
    rw [hχ.2]
    apply SubgroupFunctor.ext
    intro T
    rw [SubgroupFunctor.top_carrier]
    refine le_antisymm le_top ?_
    intro z _
    have hz : z ≫ e.hom.hom ∈ (Dynamic.parabolic χ').carrier T := by
      rw [← hP'.2, htop, SubgroupFunctor.top_carrier]
      exact Subgroup.mem_top _
    have hproj := Dynamic.parabolic_le_comap χ' (projection F B i) T hz
    change (z ≫ (blockLeviBlockInclusion F B i).hom.hom) ≫ (projection F B i).hom.hom ∈
      (Dynamic.parabolic ((χ ≫ blockLeviBlockInclusion F B i) ≫
        projection F B i)).carrier T at hproj
    rw [Category.assoc χ, blockLeviBlockInclusion_projection, Category.comp_id, Category.assoc z,
      ← Grp.comp_hom_hom, blockLeviBlockInclusion_projection, Grp.id_hom_hom,
      Category.comp_id] at hproj
    exact hproj
  have hp' := AffineWeilParabolicRadicalTransport.isParabolicSubgroup_of_isRepresentedBy hM χ' hP'
  have hr'Geom := AffineWeilParabolicRadicalTransport.isGeometricUnipotentRadical_of_isRepresentedBy
    hM χ' hP' hRep
  let : IsClosedImmersion (r' ≫ p').hom.hom.left := hr'.symm ▸ hClosed
  have hzero := hCusp _ U p' r' hp' hr'Geom hProper'
  funext x
  change subgroupConstantTerm F k (fun a => f (map F (Gᵢ i) M e a * m)) x = 0
  rw [subgroupConstantTerm_slice F k e hr.1.smooth hr.1.connectedSpace hr.1.isUnipotent hf hInv]
  rw [subgroupConstantTerm_eq_of_range_eq j (r' ≫ p') (congrArg SubgroupFunctor.range hr'.symm),
    hzero]
  rfl

end Langlands.Global.GeneralLinearStandardFamily
