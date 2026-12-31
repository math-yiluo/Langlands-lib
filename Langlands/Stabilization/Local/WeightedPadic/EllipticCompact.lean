import Langlands.Stabilization.Local.WeightedPadic.EllipticKernel
import Langlands.GroupScheme.Torus.SplitCocharacterGeneration
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicConjugacyAssembly
import Langlands.Representation.Plancherel.TorusSplitNormFactorization
import Langlands.Representation.Plancherel.RationalNormKernelCentralImage
import Langlands.Representation.Plancherel.TorusNormKernelCompactnessProof

/-! # Compactness of twisted elliptic stabilizers modulo the fixed center -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Plancherel QuotientIntegration
open Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances

namespace EllipticCompact

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem compact_image_of_valuation {T : Type} [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] {L : Type} [CommGroup L]
    (π : T →* L) (hs : Function.Surjective π) (hk : IsCompact (π.ker : Set T))
    (B : Subgroup T) [Finite (L ⧸ B.map π)] (f : T →* G) (hf : Continuous f)
    (A : Subgroup G) (hB : ∀ t ∈ B, f t ∈ A) :
    IsCompact (leftQuotientMap A '' (f.range : Set G)) := by
  let r := (QuotientGroup.mk' (B.map π)).comp π
  have hr : Function.Surjective r := (QuotientGroup.mk'_surjective _).comp hs
  choose d hd using hr
  let C := (fun t : T × T => t.1 * t.2) '' ((π.ker : Set T) ×ˢ Set.range d)
  have hc : IsCompact C :=
    (hk.prod (Set.finite_range d).isCompact).image (continuous_fst.mul continuous_snd)
  have he : leftQuotientMap A '' (f.range : Set G) = (leftQuotientMap A ∘ f) '' C := by
    ext q
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      let a := d (r t)
      have hta : π (t * a⁻¹) ∈ B.map π := by
        apply (QuotientGroup.eq_one_iff _).mp
        change r (t * a⁻¹) = 1
        rw [map_mul, map_inv, show r a = r t from hd _, mul_inv_cancel]
      obtain ⟨b, hb, hb'⟩ := hta
      have hmem : b⁻¹ * (t * a⁻¹) ∈ π.ker := by
        change π _ = 1
        rw [map_mul, map_inv, hb', inv_mul_cancel]
      refine ⟨b⁻¹ * t, ⟨(b⁻¹ * (t * a⁻¹), a), ⟨hmem, ⟨r t, rfl⟩⟩, ?_⟩, ?_⟩
      · exact (mul_assoc _ _ _).trans (by rw [inv_mul_cancel_right])
      · apply Quotient.sound
        apply QuotientGroup.rightRel_apply.mpr
        rw [map_mul, map_inv, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
        exact hB b hb
    · rintro ⟨x, _, rfl⟩
      exact ⟨f x, ⟨x, rfl⟩, rfl⟩
  rw [he]
  exact hc.image ((leftQuotient_isOpenQuotientMap A).continuous.comp hf)

private theorem compact_image_of_components {N Z : Subgroup G} (le : N ≤ Z)
    [Finite (LeftQuotient (N.subgroupOf Z))] (A : Subgroup G)
    (hc : IsCompact (leftQuotientMap A '' (N : Set G))) :
    IsCompact (leftQuotientMap A '' (Z : Set G)) := by
  let π := leftQuotientMap (N.subgroupOf Z)
  choose d hd using (leftQuotient_isOpenQuotientMap (N.subgroupOf Z)).surjective
  have he : leftQuotientMap A '' (Z : Set G) =
      ⋃ i, (rightTranslate A (d i).val) '' (leftQuotientMap A '' (N : Set G)) := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      let z : Z := ⟨x, hx⟩
      have hn : z * (d (π z))⁻¹ ∈ N.subgroupOf Z :=
        QuotientGroup.rightRel_apply.mp (Quotient.exact (hd (π z)))
      refine Set.mem_iUnion.mpr ⟨π z, _, ⟨x * (d (π z)).val⁻¹, hn, rfl⟩, ?_⟩
      change leftQuotientMap A (x * (d (π z)).val⁻¹ * (d (π z)).val) = _
      rw [inv_mul_cancel_right]
    · intro hq
      obtain ⟨i, _, ⟨n, hn, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hq
      exact ⟨n * (d i).val, Z.mul_mem (le hn) (d i).property, rfl⟩
  rw [he]
  exact isCompact_iUnion fun i => hc.image (rightTranslate A (d i).val).continuous
end

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem torus_image {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T.toGrp) {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (i : T.toGrp ⟶ G)
    (A : Subgroup (rationalPoints G))
    (ha : ∀ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ T.toGrp,
      (rationalPoints.map (χ ≫ i)).range ≤ A) :
    IsCompact (leftQuotientMap A '' ((rationalPoints.map i).range : Set _)) := by
  have hred := hT.isConnectedReductive_of_fieldSplitting
  have : IsAffineHom T.toGrp.X.hom := hred.isAffineHom
  have : Smooth T.toGrp.X.hom := hred.smooth
  have : LocallyOfFiniteType T.toGrp.X.hom := inferInstance
  have : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  obtain ⟨S, s, hs⟩ := exists_maximalSplitTorus T.toGrp
  have hs' : IsSplitComponent s := ⟨⟨hs.1, isCentral_to_commGroupScheme s⟩,
    fun _ _ h => hs.2 _ _ h.1⟩
  have := finite_rationalValuationQuotient_of_injective hred s hs'
    (hs.characterRestrict_injective_of_isTorus hT)
  have hk : IsCompact ((rationalValuationImageProjection T.toGrp).ker :
      Set (rationalPoints T.toGrp)) := by
    rw [rationalValuationImageProjection_ker]
    exact torusNormKernelCompactness F T.toGrp hT
  refine compact_image_of_valuation _ (rationalValuationImageProjection_surjective T.toGrp) hk
    (rationalPoints.map s).range (rationalPoints.map i) (continuous_rationalPointMap F i.hom.hom)
    A ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨J, _, ν, hgen⟩ := IsSplitTorus.exists_cocharacterPoints_prod hs.1.1
  obtain ⟨x, hx⟩ := hgen t
  rw [hx, map_prod]
  have hmap : ∀ j, rationalPoints.map s
      (CocharacterUniformizer.cocharacterPoints F S (ν j) (x j)) ∈ A.comap (rationalPoints.map i) := by
    intro j
    apply ha (CommGroupScheme.groupHom (ν j) ≫ s)
    refine ⟨(Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))).symm (x j), ?_⟩
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc]
    rfl
  exact (A.comap (rationalPoints.map i)).prod_mem fun j _ => hmap j

private theorem neutral_compact (M : SourceSpace F) (p : Regular M.α)
    (he : EllipticAt M.α p.val) :
    IsCompact (leftQuotientMap (fixedCenter M) '' (neutralPoints (M.D.model p).i : Set _)) := by
  let m := M.D.model p
  let T : CommGroupScheme (Spec (CommRingCat.of F)) :=
    { toGrp := identityComponent m.Z, comm := m.torus.isCommMonObj }
  let i := identityComponentι m.Z ≫ m.i
  apply torus_image (T := T) m.torus i
  intro χ
  have hfix : (χ ≫ i) ≫ (adjointAt M.α p.val).hom = χ ≫ i := by
    rw [← range_le_endomorphismFixedSubgroup_iff]
    rw [← m.represents.2]
    exact SubgroupFunctor.range_le_of_factor (χ ≫ identityComponentι m.Z) (Category.assoc _ _ _)
  have hc := (he _ hfix).range_le_center
  intro z hz
  have hzc := hc hz
  have hzp : z ∈ (rationalTwist M.α).centralizer p.val := by
    apply M.D.le p
    obtain ⟨x, rfl⟩ := hz
    exact ⟨rationalPoints.map χ x, by rw [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc]; rfl⟩
  refine ⟨hzc, ?_⟩
  change z⁻¹ * p.val * rationalPoints.mapEquiv M.α z = p.val at hzp
  change z⁻¹ * 1 * rationalPoints.mapEquiv M.α z = 1
  rw [Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hzc) p.val |>.symm, mul_assoc,
    mul_eq_left] at hzp
  rwa [mul_one]

end EllipticCompact

/-- Ellipticity kills all split directions of the neutral stabilizer modulo the
fixed center. The remaining rational components contribute finitely many translates. -/
theorem compactEllipticStabilizers : CompactEllipticStabilizers := by
  intro F _ _ _ _ _ M p he
  have := (M.D.components p).finite
  exact EllipticCompact.compact_image_of_components (M.D.le p) _
    (EllipticCompact.neutral_compact M p he)

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
