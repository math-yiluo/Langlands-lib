import Langlands.Endoscopy.Weighted.FacetHyperspecialRoots
import Langlands.GroupScheme.IntegralModel.GenericRootLie
import Langlands.GroupScheme.Reductive.EquivariantRootScale
import Langlands.GroupScheme.Reductive.LocalOppositeRootNormalization
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport
import Langlands.GroupScheme.Reductive.RootDatumUniquenessProof
import Langlands.GroupScheme.Reductive.RankOneRingSuppliedLaws
import Langlands.GroupScheme.Reductive.LocalSplitRootSpaces
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity
import Langlands.GroupScheme.IntegralModel.StrictHenselianModelPinning
import Langlands.GroupScheme.Reductive.LocalWeylNormalizationStatement
import Langlands.GroupScheme.Reductive.LocalSplitFieldComparison
import Langlands.GroupScheme.Reductive.LocalRootGroupParam
import Langlands.GroupScheme.Reductive.FibrewiseRootDatum
import Langlands.Geometry.Building.SplitIntegralPinningOfRoots
import Langlands.Ngo.PrincipalRootBracketProof

/-! # Integral Kostant root maps of a split integral model -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option maxHeartbeats 100000

namespace Langlands.GroupScheme

namespace OppositePower

open LocalSplitCell LocalSplitRootBaseChange

variable {R : Type u} [CommRing R] {I : Type u} [Fintype I]
  {G : GroupScheme (Spec (CommRingCat.of R))}

/-- The coroot Gauss relation survives base change of the coefficients. -/
theorem HasCorootGaussRelation.baseChange (A : Type u) [CommRing A] [Algebra R A]
    {i : splitTorus (Spec (CommRingCat.of R)) I ⟶ G} {nu : I → ℤ} {xp xm : Ga R ⟶ G}
    (h : HasCorootGaussRelation i nu xp xm) :
    HasCorootGaussRelation (splitTorus.baseChangeHom (K := A) G I i) nu
      (baseChangeRoot A xp) (baseChangeRoot A xm) := by
  intro W x y d hd
  apply (GroupScheme.baseChangePointsEquiv (algebraBaseMap R A) G W).injective
  have e := h ((Over.map (algebraBaseMap R A)).obj W) x y d hd
  simp only [map_mul, baseChangePointsEquiv_rootPoint, baseChangePointsEquiv_torus,
    baseChangePointsEquiv_cocharPoint]
  exact e

end OppositePower

namespace LocalSplitCell

open OppositePower

variable {k : Type u} [Field k] {I : Type u} [Fintype I]
  {G : GroupScheme (Spec (CommRingCat.of k))} {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (e : splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I ≅ T) (i : T.toGrp ⟶ G)

theorem comp_groupHom_hom_inv {Z : Over (Spec (CommRingCat.of k))}
    (t : Z ⟶ (splitTorus (Spec (CommRingCat.of k)) I).X) :
    (t ≫ (CommGroupScheme.groupHom e.hom).hom.hom) ≫ (CommGroupScheme.groupHom e.inv).hom.hom =
      t := by
  rw [Category.assoc, ← Grp.comp_hom_hom]
  change t ≫ ((CommGroupScheme.toGrpIso e).hom ≫ (CommGroupScheme.toGrpIso e).inv).hom.hom = t
  rw [Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]

/-- Transported characters take the original values. -/
theorem charValue_congr_comp (χ : characterLattice (splitTorus.commGroupScheme
      (Spec (CommRingCat.of k)) I)) (Z : Over (Spec (CommRingCat.of k)))
    (t : Z ⟶ (splitTorus (Spec (CommRingCat.of k)) I).X) :
    VectorGroup.charValue (characterLattice.congr e χ) Z
        (t ≫ (CommGroupScheme.groupHom e.hom).hom.hom) =
      VectorGroup.charValue χ Z t := by
  rw [characterLattice.congr_apply]
  unfold VectorGroup.charValue
  rw [comp_groupHom_comp, comp_groupHom_hom_inv]

theorem comp_groupHom_inv_hom {Z : Over (Spec (CommRingCat.of k))} (t : Z ⟶ T.X) :
    (t ≫ (CommGroupScheme.groupHom e.inv).hom.hom) ≫ (CommGroupScheme.groupHom e.hom).hom.hom =
      t := by
  rw [Category.assoc, ← Grp.comp_hom_hom]
  change t ≫ ((CommGroupScheme.toGrpIso e).inv ≫ (CommGroupScheme.toGrpIso e).hom).hom.hom = t
  rw [Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]

/-- A coroot Gauss relation for a split torus identified with `T` is the rank-one relation
for the transported cocharacter of `T`. -/
theorem relationOver_of_hasCorootGaussRelation {nu : I → ℤ} {xp xm : Ga k ⟶ G}
    (h : HasCorootGaussRelation (CommGroupScheme.groupHom e.hom ≫ i) nu xp xm)
    (Z : Over (Spec (CommRingCat.of k))) :
    RootCell.RelationOver i
      (cocharacterLattice.congr e (splitTorus.exponentCocharacter _ I nu)) xp xm Z := by
  intro x y x' y' w hw hx' hy'
  have hg := h Z (RootCell.crd x) (RootCell.crd y) w hw
  rw [← hx', ← hy', cocharPoint_eq_exponentCocharacter] at hg
  simp only [rootPoint, RootCell.crd, VectorGroup.scalarPoint_coordinate] at hg
  unfold RootCell.RelationAt
  rw [cocharacterLattice.congr_apply]
  simp only [mul_assoc, ← Category.assoc, comp_groupHom_comp, Grp.comp_hom_hom] at hg ⊢
  exact hg

/-- Equivariance for a split torus identified with `T` is equivariance for the transported
character of `T`. -/
theorem isTorusEquivariant_of_transport {m : I → ℤ} {x : Ga k ⟶ G}
    (hx : ∀ (Z : Over (Spec (CommRingCat.of k)))
      (t : Z ⟶ (splitTorus (Spec (CommRingCat.of k)) I).X) (c : Γ(Z.left, ⊤)),
      (t ≫ (CommGroupScheme.groupHom e.hom ≫ i).hom.hom) * rootPoint x Z c *
          (t ≫ (CommGroupScheme.groupHom e.hom ≫ i).hom.hom)⁻¹ =
        rootPoint x Z (VectorGroup.charValue (S := splitTorus.commGroupScheme _ I)
          (splitTorus.exponentCharacter _ I m) Z t * c)) :
    VectorGroup.IsTorusEquivariant i x
      (characterLattice.congr e (splitTorus.exponentCharacter _ I m)) := by
  intro Z t c
  have h := hx Z (t ≫ (CommGroupScheme.groupHom e.inv).hom.hom) c
  rw [← charValue_congr_comp e, comp_groupHom_inv_hom, Grp.comp_hom_hom, ← Category.assoc,
    comp_groupHom_inv_hom] at h
  exact h

/-- Conversely, equivariance for a transported character of `T` gives equivariance for the
split torus identified with `T`. -/
theorem equivariant_of_isTorusEquivariant {m : I → ℤ} {x : Ga k ⟶ G}
    (hx : VectorGroup.IsTorusEquivariant i x
      (characterLattice.congr e (splitTorus.exponentCharacter _ I m)))
    (Z : Over (Spec (CommRingCat.of k)))
    (t : Z ⟶ (splitTorus (Spec (CommRingCat.of k)) I).X) (c : Γ(Z.left, ⊤)) :
    (t ≫ (CommGroupScheme.groupHom e.hom ≫ i).hom.hom) * rootPoint x Z c *
        (t ≫ (CommGroupScheme.groupHom e.hom ≫ i).hom.hom)⁻¹ =
      rootPoint x Z (VectorGroup.charValue (S := splitTorus.commGroupScheme _ I)
        (splitTorus.exponentCharacter _ I m) Z t * c) := by
  have h := hx Z (t ≫ (CommGroupScheme.groupHom e.hom).hom.hom) c
  rw [charValue_congr_comp e, Category.assoc, ← Grp.comp_hom_hom] at h
  exact h

end LocalSplitCell

namespace LocalSplitCell

section Scaling

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

/-- Rescaling the source of a torus-equivariant map from `𝔾ₐ` keeps it equivariant. -/
theorem isTorusEquivariant_scaleHom {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : T.toGrp ⟶ G} {x : Ga k ⟶ G} {χ : characterLattice T}
    (h : VectorGroup.IsTorusEquivariant i x χ) (s : k) :
    VectorGroup.IsTorusEquivariant i (scaleHom s ≫ x) χ := by
  intro Z t c
  change _ * rootPoint (scaleHom s ≫ x) Z c * _ =
    rootPoint (scaleHom s ≫ x) Z (VectorGroup.charValue χ Z t * c)
  rw [rootPoint_scaleHom, rootPoint_scaleHom, mul_left_comm (baseScalar Z s)
    (VectorGroup.charValue χ Z t)]
  exact h Z t _

open Langlands.Geometry.Building in
/-- The value of a rescaled map from `𝔾ₐ` at a field element. -/
theorem fieldRootPoint_scaleHom (w : Ga k ⟶ G) (c z : k) :
    SplitIntegralPinning.fieldRootPoint (scaleHom c ≫ w) z =
      SplitIntegralPinning.fieldRootPoint w (c * z) := by
  have h : baseScalar (Over.mk (𝟙 (Spec (CommRingCat.of k)))) c =
      SplitIntegralPinning.baseRingEquiv c := rfl
  rw [SplitIntegralPinning.fieldRootPoint, SplitIntegralPinning.fieldRootPoint, rootPoint_scaleHom,
    map_mul, h]

end Scaling

end LocalSplitCell

open LocalSplitCell in
/-- The two base changes of a map from `𝔾ₐ` to a field agree. -/
theorem LocalSplitRootBaseChange.baseChangeRoot_eq_bigCell {R : Type u} [CommRing R]
    (k : Type u) [Field k] [Algebra R k] {G : GroupScheme (Spec (CommRingCat.of R))}
    (u : Ga R ⟶ G) :
    LocalSplitRootBaseChange.baseChangeRoot k u = LocalSplitBigCell.baseChangeRoot k u := by
  apply LocalSplitCell.hom_ext_rootPoint
  intro Z c
  apply (GroupScheme.baseChangePointsEquiv (algebraBaseMap R k) G Z).injective
  rw [LocalSplitRootBaseChange.baseChangePointsEquiv_rootPoint,
    LocalSplitBigCell.baseChangePointsEquiv_rootPoint]

end Langlands.GroupScheme

namespace Langlands.Endoscopy.Weighted.PinnedOrbit

open Langlands.GroupScheme Langlands.Ngo Langlands.GroupScheme.Lie
open Langlands.GroupScheme.LocalSplitCell Langlands.GroupScheme.OppositePower
open Langlands.Geometry.Building
open scoped Langlands.GroupScheme.Lie.FieldLie

local instance (A : Type u) [CommRing A] : IsAffineHom (Ga A).X.hom :=
  VectorGroup.isAffineHom_groupScheme _ 1

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]

set_option maxHeartbeats 1000000 in
/-- **Integral Kostant root maps.** Let `N` be a reductive model over a local domain `R` of a
group `G` over its fraction field `K`, with a closed fibrewise maximal split torus `j` whose
generic fibre is the torus of a split pinning `p` of `G`. If the pinned vector of a simple
root `a` is primitive in the Lie lattice of `N` (its `K`-multiples in the lattice are exactly
the `R`-multiples), then for Kostant root maps of `p` with coefficients one, the points
`x_a(1)` and `x_{-a}(-1)` are integral points of `N`. -/
theorem kostantRootPoints_mem_integralPoints (N : IntegralModel R K G) (hN : IsReductive N.group)
    {I : Type u} [Fintype I] [DecidableEq I]
    (j : splitTorus (Spec (CommRingCat.of R)) I ⟶ N.group) (hjc : IsClosedSubgroup j)
    (hmax : IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme _ I) j)
    (p : SplitPinning G) (e : splitTorus.commGroupScheme (Spec (CommRingCat.of K)) I ≅ p.torus)
    (he : N.genericSplitTorusHom j = CommGroupScheme.groupHom e.hom ≫ p.inclusion)
    (h2 : (2 : K) ≠ 0) (r : KostantRootMaps p (fun _ => 1)) (a : p.base.support)
    (hprim : ∀ z : K, (GenericLie.equiv R G).symm (z • p.pinning.rootVector a) ∈ N.lieLattice ↔
      z ∈ (algebraMap R K).range) :
    SplitIntegralPinning.fieldRootPoint (r.pos a) 1 ∈ N.integralPoints ∧
      SplitIntegralPinning.fieldRootPoint (r.neg a) (-1) ∈ N.integralPoints := by
  classical
  have := hN.isAffineHom
  have := hN.smooth
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  -- The root datum of the split torus and its comparison with the pinning.
  obtain ⟨J, P, hP, -⟩ := localSplitDataOfFibrewiseMaximalTorus R N.group hN I j hjc hmax
  have hPK := N.isRootDatumOf_genericSplitTorusHom j hP
  have hsq : N.genericSplitTorusHom j ≫ (Iso.refl G).hom =
      CommGroupScheme.groupHom e.hom ≫ p.inclusion := by
    rw [Iso.refl_hom, Category.comp_id, he]
  have hQ := hPK.torusTransport e (Iso.refl G) hsq
  obtain ⟨σ, hσr, hσc⟩ := rootDatumUniqueness K G p.isConnectedReductive p.torus p.isSplitTorus
    p.inclusion p.isMaximalTorus J p.rootIndex _ p.rootDatum hQ p.isRootDatum
  obtain ⟨β, hβ⟩ : ∃ β, σ β = (a : p.rootIndex) := ⟨σ.symm a, σ.apply_symm_apply _⟩
  have hroot : characterLattice.congr e (splitTorus.exponentCharacter _ I (P.root β)) =
      p.rootDatum.root a := by
    have h := congrFun hσr β
    simp only [Function.comp_apply, hβ, torusTransportRootDatum_root,
      CoordinateRootDatum.fieldRealization_root] at h
    exact h.symm
  have hcoroot : cocharacterLattice.congr e (splitTorus.exponentCocharacter _ I (P.coroot β)) =
      p.rootDatum.coroot a := by
    have h := congrFun hσc β
    simp only [Function.comp_apply, hβ, torusTransportRootDatum_coroot,
      CoordinateRootDatum.fieldRealization_coroot] at h
    exact h.symm
  have hnegroot : characterLattice.congr e (splitTorus.exponentCharacter _ I (-P.root β)) =
      -p.rootDatum.root a := by
    rw [splitTorus.exponentCharacter_neg, map_neg, hroot]
  -- Integral root parametrizations normalized by the Gauss relation.
  obtain ⟨xp, hxp⟩ := LocalRootGroup.exists_rootParametrization hN j hmax hP β
  obtain ⟨xm, hxm⟩ := LocalRootGroup.exists_rootParametrization hN j hmax hP
    (P.reflectionPerm β β)
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self] at hxm
  obtain ⟨d, hgauss, -, -⟩ :=
    LocalSplitCell.exists_unit_oppositeNormalization hN j hjc hmax hP β hxp hxm
  have hg := hgauss.baseChange K
  rw [LocalSplitRootBaseChange.baseChangeRoot_scaleHom] at hg
  have hg2 := hg.comp N.genericIso.hom
  rw [Category.assoc, LocalSplitRootBaseChange.baseChangeRoot_eq_bigCell,
    LocalSplitRootBaseChange.baseChangeRoot_eq_bigCell, ← N.genericRootHom_eq,
    ← N.genericRootHom_eq, ← N.genericSplitTorusHom_eq, he] at hg2
  -- The generic root maps and their tangent vectors.
  set δ : K := algebraMap R K (d : R)
  have hXp := N.isRootParametrization_genericRootHom j hxp
  have hXm := N.isRootParametrization_genericRootHom j hxm
  rw [he] at hXp hXm
  have hpEq : VectorGroup.IsTorusEquivariant p.inclusion (N.genericRootHom xp)
      (p.rootDatum.root a) := by
    have h := isTorusEquivariant_of_transport e p.inclusion hXp.equivariant
    rwa [hroot] at h
  have hmEq : VectorGroup.IsTorusEquivariant p.inclusion (scaleHom δ ≫ N.genericRootHom xm)
      (-p.rootDatum.root a) := by
    have h := isTorusEquivariant_of_transport e p.inclusion hXm.equivariant
    rw [hnegroot] at h
    exact isTorusEquivariant_scaleHom h δ
  have hrel : ∀ Z, RootCell.RelationOver p.inclusion (p.rootDatum.coroot a)
      (N.genericRootHom xp) (scaleHom δ ≫ N.genericRootHom xm) Z := by
    intro Z
    have h := relationOver_of_hasCorootGaussRelation e p.inclusion hg2 Z
    rwa [hcoroot] at h
  have hsm : ∀ (y : Ga K ⟶ G) (t : K),
      targetMapLinear (scaleHom t ≫ y) K (gaEpsilon K) = t • targetMapLinear y K (gaEpsilon K) :=
    fun y t => targetMap_scaleHom_comp_gaEpsilon y t
  obtain ⟨s, hs1, hs2⟩ := linked_scale h2 r a hpEq hmEq hrel
  -- The scalar `s` is the image of a unit of `R`.
  have hlp := N.lieMap_targetMap_gaEpsilon xp
  have hlps : N.lieMap (targetMapLinear xp (CommRingCat.of R)
        (gaEpsilon (R := R) (CommRingCat.of R))) =
      (GenericLie.equiv R G).symm (s • p.pinning.rootVector a) := by
    rw [hlp]
    exact congrArg (GenericLie.equiv R G).symm hs1
  obtain ⟨s0, rfl⟩ := (hprim s).mp ((N.mem_lieLattice _).mpr ⟨_, hlps⟩)
  have hs0 : IsUnit s0 := by
    by_contra hnu
    have hmem : s0 ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal s0).mpr hnu
    obtain ⟨Y, hY⟩ := (N.mem_lieLattice _).mp ((hprim 1).mpr ⟨1, map_one _⟩)
    have hYs : N.lieMap (s0 • Y) =
        N.lieMap (targetMapLinear xp (CommRingCat.of R)
        (gaEpsilon (R := R) (CommRingCat.of R))) := by
      rw [map_smul, hY, one_smul, hlps, map_smul, algebraMap_smul]
    have : Mono xp.hom.hom := hxp.represents.1
    exact N.targetMap_ne_smul_of_mono xp hmem Y (N.lieMap_injective hYs).symm
  have hea := p.pinning.rootVector_ne_zero a
  constructor
  · -- The positive Kostant root map is `x_a ∘ (c ·)` with `c = s⁻¹`.
    have hw := r.pos_weight a
    rw [← hroot] at hw
    obtain ⟨c, hc⟩ := hXp.exists_scalar_of_equivariant (P.ne_zero β) (r.pos a)
      (equivariant_of_isTorusEquivariant e p.inclusion hw)
    have ht := r.tangent a
    rw [hc, hsm, hs1] at ht
    simp only [Int.cast_one, smul_smul, one_mul] at ht
    have hcs : c * algebraMap R K s0 = 1 :=
      smul_left_injective K hea (ht.trans (one_smul K _).symm)
    have hcR : c = algebraMap R K ((hs0.unit⁻¹ : Rˣ) : R) := by
      have h1 : algebraMap R K s0 * algebraMap R K ((hs0.unit⁻¹ : Rˣ) : R) = 1 := by
        rw [← map_mul, IsUnit.mul_val_inv, map_one]
      calc c = c * (algebraMap R K s0 * algebraMap R K ((hs0.unit⁻¹ : Rˣ) : R)) := by
            rw [h1, mul_one]
        _ = algebraMap R K ((hs0.unit⁻¹ : Rˣ) : R) := by rw [← mul_assoc, hcs, one_mul]
    rw [hc, fieldRootPoint_scaleHom, mul_one, IntegralModel.fieldRootPoint_genericRootHom,
      N.genericRootValue_mem_integralPoints_iff xp hxp.isClosedSubgroup]
    exact ⟨_, hcR.symm⟩
  · -- The negative Kostant root map is `x_{-a} ∘ (s δ ·)`.
    have hw := r.neg_weight a
    rw [← hnegroot] at hw
    obtain ⟨c, hc⟩ := hXm.exists_scalar_of_equivariant (neg_ne_zero.mpr (P.ne_zero β)) (r.neg a)
      (equivariant_of_isTorusEquivariant e p.inclusion hw)
    have hXm0 : targetMapLinear (N.genericRootHom xm) K (gaEpsilon K) ≠ 0 := by
      intro h0
      have hb : ⁅targetMapLinear (N.genericRootHom xp) K (gaEpsilon K),
          targetMapLinear (scaleHom δ ≫ N.genericRootHom xm) K (gaEpsilon K)⁆ = corootH p a :=
        LinkedRoots.bracket_eq hrel
      rw [hsm, h0, smul_zero, lie_zero] at hb
      exact corootH_ne_zero' h2 a hb.symm
    rw [hc, hsm, hsm, smul_smul] at hs2
    have hcv : c = algebraMap R K s0 * δ := smul_left_injective K hXm0 hs2
    rw [hc, fieldRootPoint_scaleHom, IntegralModel.fieldRootPoint_genericRootHom,
      N.genericRootValue_mem_integralPoints_iff xm hxm.isClosedSubgroup, hcv]
    exact ⟨-(s0 * (d : R)), by rw [map_neg, map_mul, mul_neg_one]⟩

end Langlands.Endoscopy.Weighted.PinnedOrbit
