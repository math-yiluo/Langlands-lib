import Langlands.Endoscopy.Weighted.FacetWordIntegrality
import Langlands.Endoscopy.Weighted.PinnedTransition
import Langlands.Endoscopy.Weighted.PinnedNormalizerWord
import Langlands.Endoscopy.Weighted.FacetSplitRootMaps
import Langlands.Endoscopy.Weighted.PinnedWordSignGroup
import Langlands.GroupScheme.Reductive.IsogenyRootParametrization
import Langlands.GroupScheme.Rational.RootFactorPairConsequences
import Langlands.Covering.BrylinskiDeligne.FactorSteinbergRootComparison
import Langlands.GroupScheme.Reductive.AffineRootLieDerivative
import Langlands.AbelianScheme.MultiplicationSign
import Langlands.GroupScheme.Reductive.LocalSplitFieldComparison
import Langlands.GroupScheme.Reductive.SplitBigCellField
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights
import Langlands.Endoscopy.Weighted.KostantCorrectionRankOne

/-! # Simple lifts under a homomorphism of pinned groups matching two simple roots -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.LocalSplitCell Langlands.GroupScheme.LinkedRootParametrization
open Langlands.GroupScheme.RankOneRootCellRelation (cu cu_neg charValue_eq_cu)
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.PinnedRankOne

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {k : Type u} [Field k] {G G' : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom]

omit [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] in
/-- Equivariance of an additive line is preserved by a homomorphism of groups. -/
theorem isTorusEquivariant_comp {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : T.toGrp ⟶ G'} {x : Ga k ⟶ G'} {α : characterLattice T}
    (hx : VectorGroup.IsTorusEquivariant i x α) (A : G' ⟶ G) :
    VectorGroup.IsTorusEquivariant (i ≫ A) (x ≫ A) α := by
  intro Z t c
  have h := congrArg (· ≫ A.hom.hom) (hx Z t c)
  simp only [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc] at h
  simpa only [Grp.comp_hom_hom, Category.assoc] using h

omit [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] in
/-- Equivariance through a torus isomorphism followed by a torus. -/
theorem isTorusEquivariant_of_iso {T T' : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : T'.toGrp ⟶ G} (Φ : T ≅ T') {x : Ga k ⟶ G} {α : characterLattice T'}
    (hx : VectorGroup.IsTorusEquivariant (CommGroupScheme.groupHom Φ.hom ≫ i) x (Φ.hom ≫ α)) :
    VectorGroup.IsTorusEquivariant i x α := by
  have : IsIso (CommGroupScheme.groupHom Φ.hom) :=
    ⟨⟨CommGroupScheme.groupHom Φ.inv, congrArg CommGroupScheme.groupHom Φ.hom_inv_id,
      congrArg CommGroupScheme.groupHom Φ.inv_hom_id⟩⟩
  exact VectorGroup.IsTorusEquivariant.of_torusPullback Φ.hom (isIsogeny_of_isIso _) hx

variable {q : SplitPinning G}

/-- The positive Kostant map of a simple root represents its root subgroup. -/
theorem pos_represents (m : KostantRootMaps q (fun _ => 1)) (a : q.base.support) :
    (RelativeRoot.subgroup q.inclusion (q.rootDatum.root a)).IsRepresentedBy (m.pos a) := by
  have : Module.Finite ℤ (characterLattice q.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite q.isSplitTorus).2
  have : q.rootDatum.IsReduced := q.isReduced
  obtain ⟨S⟩ := SplitExistence.nonempty_simpleRootData q.rootDatum q.base
  obtain ⟨Mc⟩ := (S.toChevalleyLieData.toChevalleyData).nonempty_chevGroup k
  rw [Facet.KostantRootMaps.pos_eq_chevalley m Mc a]
  exact (q.chevalleyRootParametrization Mc a.val).represents

/-- The negative Kostant map of a simple root represents the opposite root subgroup. -/
theorem neg_represents (m : KostantRootMaps q (fun _ => 1)) (a : q.base.support)
    (hE : ∃ y : k, y ≠ 0 ∧ 1 + y ≠ 0) :
    (RelativeRoot.subgroup q.inclusion (-q.rootDatum.root a)).IsRepresentedBy (m.neg a) := by
  have : Module.Finite ℤ (characterLattice q.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite q.isSplitTorus).2
  have : q.rootDatum.IsReduced := q.isReduced
  obtain ⟨S⟩ := SplitExistence.nonempty_simpleRootData q.rootDatum q.base
  obtain ⟨Mc⟩ := (S.toChevalleyLieData.toChevalleyData).nonempty_chevGroup k
  have hr : q.rootDatum.root (q.rootDatum.reflectionPerm a a) = -q.rootDatum.root a := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  rw [PinnedWordSign.neg_eq_chevalley_one m Mc a hE, ← hr]
  exact (q.chevalleyRootParametrization Mc _).represents

section Algebra

variable {R H : Type*} [CommRing R] [Group H] (A B : R → H) (D : Rˣ → H)
    (addB : ∀ x y, B (x + y) = B x * B y)
    (rel : ∀ x y (v : Rˣ), v.val = 1 + x * y →
      A x * B y = B ((v⁻¹).val * y) * D v * A ((v⁻¹).val * x))

include addB rel in
/-- The negative-positive-negative word at a unit, from the rank-one relation. -/
theorem triple (v : Rˣ)
    (scale : D v * B (-1) * (D v)⁻¹ = B ((v⁻¹).val ^ 2 * (-1))) :
    B (-(v⁻¹).val) * A v.val * B (-(v⁻¹).val) = D v * (B (-1) * A 1 * B (-1)) := by
  have e := rel v.val (1 - (v⁻¹).val) v (by rw [mul_sub, mul_one, Units.mul_inv]; ring)
  rw [Units.inv_mul] at e
  rw [mul_inv_eq_iff_eq_mul] at scale
  calc
    _ = B (-(v⁻¹).val) * (A v.val * B (1 - (v⁻¹).val)) * B (-1) := by
      rw [mul_assoc, mul_assoc, mul_assoc, ← addB, show 1 - (v⁻¹).val + -1 = -(v⁻¹).val by ring]
    _ = _ := by
      rw [e, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← addB,
        show -(v⁻¹).val + (v⁻¹).val * (1 - (v⁻¹).val) = (v⁻¹).val ^ 2 * (-1) by ring,
        ← scale]
      simp only [mul_assoc]

end Algebra

section RankOne

variable {c : q.base.support → ℤ} (r : KostantRootMaps q c) (a : q.base.support)
  (Z : Over (Spec (CommRingCat.of k)))

/-- The rank-one relation of Kostant root maps on scalar points. -/
theorem rootPoint_mul_rootPoint (x y : Γ(Z.left, ⊤)) (v : Γ(Z.left, ⊤)ˣ)
    (hv : v.val = 1 + x * y) :
    rootPoint (r.pos a) Z x * rootPoint (r.neg a) Z y =
      rootPoint (r.neg a) Z ((v⁻¹).val * y) *
        cocharacterPointAt Z q.inclusion (q.rootDatum.coroot a) v *
          rootPoint (r.pos a) Z ((v⁻¹).val * x) := by
  let s := VectorGroup.scalarPoint (CommRingCat.of k) Z
  have h (b : Γ(Z.left, ⊤)) : RootCell.crd (s b) = b := by
    rw [RootCell.crd, VectorGroup.coordinates_scalarPoint]
  exact r.relation a Z (s x) (s y) (s ((v⁻¹).val * x)) (s ((v⁻¹).val * y)) v
    (by rwa [h, h]) (by rw [h, h]) (by rw [h, h])

/-- The negative-positive-negative word at a unit is the coroot value times the Weyl point. -/
theorem scaled_weylPoint (v : Γ(Z.left, ⊤)ˣ) :
    rootPoint (r.neg a) Z (-(v⁻¹).val) * rootPoint (r.pos a) Z v.val *
      rootPoint (r.neg a) Z (-(v⁻¹).val) =
    cocharacterPointAt Z q.inclusion (q.rootDatum.coroot a) v *
      G.constantPoint (LocalSplitCell.weylPoint (r.pos a) (r.neg a)) Z := by
  rw [constantPoint_weylPoint]
  apply triple (rootPoint (r.pos a) Z) (rootPoint (r.neg a) Z)
    (cocharacterPointAt Z q.inclusion (q.rootDatum.coroot a)) (rootPoint_add _ _)
    (rootPoint_mul_rootPoint r a Z) v
  have h := r.neg_weight a Z ((Gm.pointsEquiv _ Z).symm v ≫
    (CommGroupScheme.groupHom (q.rootDatum.coroot a)).hom.hom) (-1)
  rw [charValue_eq_cu, cu_neg, cu_cocharacterAt, KostantTransition.pairing_two, zpow_two,
    mul_inv, Units.val_mul, ← sq] at h
  simp only [Category.assoc] at h
  exact h

end RankOne

section Transport

variable {p' : SplitPinning G'}

open scoped MonoidalCategory

local instance : IsAffineHom (Ga k).X.hom := VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1

local notation "pt" => 𝟙_ (Over (Spec (CommRingCat.of k)))

/-- A homomorphism of pinned groups that restricts to an isomorphism of the tori, carries the
simple root `i` back to the simple root `j`, and has differential carrying the root vector of
`j` to `c` times the root vector of `i`, carries the Kostant root maps of `j` to those of `i`
rescaled by `c` and by `c⁻¹`. -/
theorem comp_eq_scaleHom (m' : KostantRootMaps p' (fun _ => 1))
    (m : KostantRootMaps q (fun _ => 1)) (hE : ∃ y : k, y ≠ 0 ∧ 1 + y ≠ 0) (A : G' ⟶ G)
    (Φ : p'.torus ≅ q.torus)
    (hA : p'.inclusion ≫ A = CommGroupScheme.groupHom Φ.hom ≫ q.inclusion)
    (j : p'.base.support) (i : q.base.support)
    (hroot : Φ.hom ≫ q.rootDatum.root i = p'.rootDatum.root j) (c : kˣ)
    (hc : Lie.targetMapLinear A k (p'.pinning.rootVector j) = (c : k) • q.pinning.rootVector i) :
    m'.pos j ≫ A = scaleHom (c : k) ≫ m.pos i ∧
      m'.neg j ≫ A = scaleHom ((c⁻¹ : kˣ) : k) ≫ m.neg i := by
  have hα : q.rootDatum.root i ≠ 0 := q.rootDatum.ne_zero i
  have hpos : VectorGroup.IsTorusEquivariant q.inclusion (m'.pos j ≫ A)
      (q.rootDatum.root i) := by
    have h := isTorusEquivariant_comp (m'.pos_weight j) A
    rw [hA, ← hroot] at h
    exact isTorusEquivariant_of_iso Φ h
  have hneg : VectorGroup.IsTorusEquivariant q.inclusion (m'.neg j ≫ A)
      (-q.rootDatum.root i) := by
    have h := isTorusEquivariant_comp (m'.neg_weight j) A
    rw [hA, ← hroot, ← Preadditive.comp_neg] at h
    exact isTorusEquivariant_of_iso Φ h
  obtain ⟨l, hl⟩ := Facet.exists_eq_scaleHom_comp_of_factor hα (pos_represents m i)
    (m.pos_weight i) hpos
  obtain ⟨l₂, hl₂⟩ := Facet.exists_eq_scaleHom_comp_of_factor (neg_ne_zero.mpr hα)
    (neg_represents m i hE) (m.neg_weight i) hneg
  have hlc : l = c := by
    have h := congrArg (fun f => Lie.targetMapLinear f k (gaEpsilon k)) hl
    have hs : Lie.targetMapLinear (scaleHom l ≫ m.pos i) k (gaEpsilon k) =
        l • Lie.targetMapLinear (m.pos i) k (gaEpsilon k) :=
      targetMap_scaleHom_comp_gaEpsilon (m.pos i) l
    rw [hs] at h
    rw [Lie.targetMapLinear_comp, LinearMap.comp_apply] at h
    have h' := m'.tangent j
    have h'' := m.tangent i
    simp only [Int.cast_one, one_smul] at h' h''
    rw [h', hc, h''] at h
    exact (smul_left_injective k (q.pinning.rootVector_ne_zero i) h).symm
  subst hlc
  refine ⟨hl, ?_⟩
  have : Nontrivial Γ((pt).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have hN : LocalSplitCell.weylPoint (m'.pos j) (m'.neg j) ≫ A.hom.hom ∈
      normalizerPoints q.inclusion :=
    ⟨_, Covering.BrylinskiDeligne.FactorSteinbergRoot.isNormalizingPoint_of_square A Φ hA
      (KostantTransition.normalizes m' j)⟩
  rw [← weylPoint_comp, hl, hl₂] at hN
  simp only [LocalSplitCell.weylPoint, rootPoint_scaleHom] at hN
  set v : Γ((pt).left, ⊤)ˣ := Units.map (baseScalar pt).toMonoidHom c with hvdef
  have hv : baseScalar pt (c : k) * 1 = v.val := by simp [hvdef]
  rw [hv] at hN
  have hmem (s : Γ((pt).left, ⊤)) : rootPoint (m.neg i) pt s ∈
      (RelativeRoot.subgroup q.inclusion (-q.rootDatum.root i)).carrier (Over.mk (𝟙 _)) :=
    (SplitBigCell.mem_iff_exists_rootPoint (neg_represents m i hE) _).mpr ⟨s, rfl⟩
  have hx : rootPoint (m.pos i) pt v.val ∈
      (RelativeRoot.subgroup q.inclusion (q.rootDatum.root i)).carrier (Over.mk (𝟙 _)) :=
    (SplitBigCell.mem_iff_exists_rootPoint (pos_represents m i) _).mpr ⟨_, rfl⟩
  have hx1 : rootPoint (m.pos i) pt v.val ≠ 1 := by
    rw [← rootPoint_zero (m.pos i) pt]
    exact fun h => v.ne_zero (SplitBigCell.rootPoint_injective (pos_represents m i) pt h)
  have : Mono q.inclusion.hom.hom.left := q.isMaximalTorus.2.1.mono
  have hW := scaled_weylPoint m i pt v
  rw [constantPoint_weylPoint] at hW
  have hN' : rootPoint (m.neg i) pt (-(v⁻¹).val) * rootPoint (m.pos i) pt v.val *
      rootPoint (m.neg i) pt (-(v⁻¹).val) ∈ normalizerPoints q.inclusion := by
    have hw : rootPoint (m.neg i) pt (-1) * rootPoint (m.pos i) pt 1 *
        rootPoint (m.neg i) pt (-1) ∈ normalizerPoints q.inclusion :=
      ⟨_, KostantTransition.normalizes m i⟩
    rw [hW]
    refine Subgroup.mul_mem _ ?_ hw
    apply torusNormalizer_le_normalizerPoints q.inclusion
    exact SubgroupFunctor.le_normalizer _ _ (SubgroupFunctor.mem_range.mpr
      ⟨(Gm.pointsEquiv _ pt).symm v ≫ (CommGroupScheme.groupHom (q.rootDatum.coroot i)).hom.hom,
        by rw [cocharacterPointAt_apply, Category.assoc]⟩)
  have heq := RelativeRoot.IsOppositeFactorPair.eq q.inclusion q.isSplitTorus hα hx hx1
    (p := (rootPoint (m.neg i) pt (baseScalar pt l₂ * -1),
      rootPoint (m.neg i) pt (baseScalar pt l₂ * -1)))
    ⟨hmem _, hmem _, hN⟩
    (q := (rootPoint (m.neg i) pt (-(v⁻¹).val), rootPoint (m.neg i) pt (-(v⁻¹).val)))
    ⟨hmem _, hmem _, hN'⟩
  have h1 : rootPoint (m.neg i) pt (baseScalar pt l₂ * -1) =
      rootPoint (m.neg i) pt (-(v⁻¹).val) := congrArg Prod.fst heq
  have h2 := SplitBigCell.rootPoint_injective (neg_represents m i hE) pt h1
  have hvinv : (v⁻¹).val = baseScalar pt ((c⁻¹ : kˣ) : k) := by simp [hvdef]
  rw [hvinv, mul_neg_one, neg_inj] at h2
  rw [hl₂, (baseScalar pt).injective h2]

/-- A homomorphism of pinned groups that restricts to an isomorphism of the tori, carries the
simple root `i` back to the simple root `j`, and has differential carrying the root vector of
`j` to `c` times the root vector of `i`, sends the Weyl point of `j` to the value of the coroot
of `i` at `c` times the Weyl point of `i`. -/
theorem weylPoint_comp_eq (m' : KostantRootMaps p' (fun _ => 1))
    (m : KostantRootMaps q (fun _ => 1)) (hE : ∃ y : k, y ≠ 0 ∧ 1 + y ≠ 0) (A : G' ⟶ G)
    (Φ : p'.torus ≅ q.torus)
    (hA : p'.inclusion ≫ A = CommGroupScheme.groupHom Φ.hom ≫ q.inclusion)
    (j : p'.base.support) (i : q.base.support)
    (hroot : Φ.hom ≫ q.rootDatum.root i = p'.rootDatum.root j) (c : kˣ)
    (hc : Lie.targetMapLinear A k (p'.pinning.rootVector j) = (c : k) • q.pinning.rootVector i) :
    LocalSplitCell.weylPoint (m'.pos j) (m'.neg j) ≫ A.hom.hom =
      cocharacterPointAt pt q.inclusion (q.rootDatum.coroot i)
          (Units.map (baseScalar pt).toMonoidHom c) *
        LocalSplitCell.weylPoint (m.pos i) (m.neg i) := by
  obtain ⟨hl, hl₂⟩ := comp_eq_scaleHom m' m hE A Φ hA j i hroot c hc
  set v : Γ((pt).left, ⊤)ˣ := Units.map (baseScalar pt).toMonoidHom c with hvdef
  have hW := scaled_weylPoint m i pt v
  rw [constantPoint_weylPoint] at hW
  rw [← weylPoint_comp, hl, hl₂]
  simp only [LocalSplitCell.weylPoint, rootPoint_scaleHom]
  have h1 : baseScalar pt (c : k) * 1 = v.val := by simp [hvdef]
  have h2 : baseScalar pt ((c⁻¹ : kˣ) : k) * -1 = -(v⁻¹).val := by simp [hvdef]
  rw [h1, h2, hW]

/-- Under the same hypotheses, the homomorphism carries the coroot of `j` to the coroot of
`i` on points. -/
theorem cocharacterPointAt_comp_eq (m' : KostantRootMaps p' (fun _ => 1))
    (m : KostantRootMaps q (fun _ => 1)) (hE : ∃ y : k, y ≠ 0 ∧ 1 + y ≠ 0) (A : G' ⟶ G)
    (Φ : p'.torus ≅ q.torus)
    (hA : p'.inclusion ≫ A = CommGroupScheme.groupHom Φ.hom ≫ q.inclusion)
    (j : p'.base.support) (i : q.base.support)
    (hroot : Φ.hom ≫ q.rootDatum.root i = p'.rootDatum.root j) (c : kˣ)
    (hc : Lie.targetMapLinear A k (p'.pinning.rootVector j) = (c : k) • q.pinning.rootVector i)
    (Z : Over (Spec (CommRingCat.of k))) (v : Γ(Z.left, ⊤)ˣ) :
    cocharacterPointAt Z p'.inclusion (p'.rootDatum.coroot j) v ≫ A.hom.hom =
      cocharacterPointAt Z q.inclusion (q.rootDatum.coroot i) v := by
  obtain ⟨hl, hl₂⟩ := comp_eq_scaleHom m' m hE A Φ hA j i hroot c hc
  set a := baseScalar Z (c : k)
  set b := baseScalar Z ((c⁻¹ : kˣ) : k)
  have hab : a * b = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have e3 := congrArg (· ≫ A.hom.hom) (rootPoint_mul_rootPoint m' j Z 1 (v.val - 1) v
    (by ring))
  simp only [MonObj.mul_comp, ← rootPoint_comp, hl, hl₂, rootPoint_scaleHom, mul_one] at e3
  have e2 : rootPoint (m.pos i) Z a * rootPoint (m.neg i) Z (b * (v.val - 1)) =
      rootPoint (m.neg i) Z (b * ((v⁻¹).val * (v.val - 1))) *
        cocharacterPointAt Z q.inclusion (q.rootDatum.coroot i) v *
          rootPoint (m.pos i) Z (a * (v⁻¹).val) := by
    convert rootPoint_mul_rootPoint m i Z a (b * (v.val - 1)) v
      (by linear_combination (1 - v.val) * hab) using 3 <;> ring_nf
  exact mul_left_cancel (mul_right_cancel (e3.symm.trans e2))

end Transport

end Langlands.Endoscopy.Weighted.PinnedRankOne
