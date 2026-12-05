import Langlands.Covering.BrylinskiDeligne.ChevalleySteinbergProjection
import Langlands.GroupScheme.Reductive.SplitPinningBaseChange
import Langlands.GroupScheme.Rational.EvenChainFieldBaseChange
import Langlands.GroupScheme.Rational.SteinbergRootFieldBaseChange
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Rational.RootParametrizationScalars
import Langlands.GroupScheme.Rational.RootFactorPairConsequences
import Langlands.GroupScheme.Rational.CrossTorusWeylTransport
import Langlands.GroupScheme.Rational.CrossTorusRootTransport
import Langlands.Geometry.Building.SplitTorusNormalizerBaseChange
import Langlands.GroupScheme.Rational.SteinbergRootRepresentatives
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Rational.AdjacentSimpleRootCommutator
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverFieldChange

/-!
# Signed root points of Chevalley models under change of field

Let `K / k` be a field extension, `p` a split pinning of an affine group scheme over `k` with a
Chevalley model `M`, and `pK : p.BaseChange K` a base change of the pinning with a Chevalley
model `MK`. Scalar extension of rational points carries the root subgroups, root maps and
torus normalizer of `p` to those of `pK.pinning`. Hence it carries the signed root point
`x_a(t)` of `M` to a point `x_a(c_a t)` of `MK`, with a unit scale `c_a ∈ Kˣ`. The normalized
simple root maps fix `c_a = 1` on simple roots. Opposite root factor pairs are unique, which
gives `c_{-a} = c_a⁻¹`. Conjugation by the simple Weyl words `w_i(1)` changes the scales only
by signs, so induction over simple reflections gives `c_a = ±1`. The main theorem
`exists_sign_rationalExtend_pinnedSteinbergRoot` gives signs `ε_a` that are `1` on simple
roots and equal on opposite roots, and the module proves
`PinnedSteinbergRootBaseChangeStatement` with it.

Steinberg, *Lectures on Chevalley Groups* (AMS, 2016), Chapter 1, Theorem 1 and Remark (a),
and Chapter 3, Lemmas 19 and 20.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Langlands.GroupScheme.SplitPinning.BaseChange

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] {p : SplitPinning G}
  (pK : p.BaseChange K)

local notation "bc" => algebraBaseMap k K

local instance standardAffine (F : Type u) [Field F] (d : ℕ) :
    IsAffineHom (VectorGroup.groupScheme (CommRingCat.of F) d).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of F) d

local instance standardBaseChangeAffine (d : ℕ) :
    IsAffineHom ((GroupScheme.baseChange bc).obj
      (VectorGroup.groupScheme (CommRingCat.of k) d)).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd _ bc)
  infer_instance

local instance standardFiniteType (d : ℕ) :
    LocallyOfFiniteType (VectorGroup.groupScheme (CommRingCat.of k) d).X.hom := by
  have := RelativeRoot.IsVectorGroupOfDimension.smooth
    ⟨VectorGroup.coordinates (CommRingCat.of k) d, VectorGroup.isNaturalVectorCoordinates⟩
  infer_instance

/-- The root subgroup of the base-changed pinning at `a` is the base change of the root
subgroup of `p` at the corresponding root. -/
theorem subgroup_root_eq (a : pK.pinning.rootIndex) :
    RelativeRoot.subgroup pK.pinning.inclusion (pK.pinning.rootDatum.root a) =
      (RelativeRoot.subgroup p.inclusion (p.rootDatum.root (pK.indexEquiv a))).baseChange bc := by
  have hsq : pK.pinning.inclusion ≫ (CategoryTheory.Iso.refl (baseChanged k K G)).hom =
      CommGroupScheme.groupHom pK.torusIso.hom ≫ p.baseChangeInclusion K := by
    rw [CategoryTheory.Iso.refl_hom, Category.comp_id, pK.inclusion_eq]
  have h := RelativeRoot.subgroup_comap_of_transport pK.torusIso (CategoryTheory.Iso.refl _) hsq
    (pK.pinning.rootDatum.root a)
  rw [pK.root_eq a] at h
  rw [← h, ← RelativeRoot.subgroup_baseChange]
  ext T g
  rw [SubgroupFunctor.mem_comap]
  simp only [CategoryTheory.Iso.refl_hom, Grp.id_hom_hom, Category.comp_id]

variable {pK} in
/-- The scalar extension of a root parametrization of `p` at the root corresponding to `a`,
regarded as a root parametrization of the base-changed pinning at `a`. -/
def rootParametrization {a : pK.pinning.rootIndex}
    (x : p.RootParametrization (pK.indexEquiv a)) : pK.pinning.RootParametrization a where
  hom := x.fieldBaseChangeHom (F := K)
  represents := by
    have h := x.represents.baseChange bc
    rw [pK.subgroup_root_eq a]
    refine ⟨?_, ?_⟩
    · have : Mono ((GroupScheme.baseChange bc).map x.hom).hom.hom := h.1
      change Mono ((VectorGroup.fieldBaseChangeIso k K 1).inv.hom.hom ≫
        ((GroupScheme.baseChange bc).map x.hom).hom.hom)
      set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
      infer_instance
    · exact (SubgroupFunctor.range_iso_comp (VectorGroup.fieldBaseChangeIso k K 1).symm
        ((GroupScheme.baseChange bc).map x.hom)).trans h.2
  isClosedSubgroup := x.fieldBaseChangeHom_isClosedSubgroup
  torus_equivariant T t c := by
    have hroot : pK.pinning.rootDatum.root a = pK.torusIso.hom ≫
        characterLattice.baseChange bc p.torus (p.rootDatum.root (pK.indexEquiv a)) := by
      rw [← pK.root_eq a, characterLattice.congr_apply, Iso.hom_inv_id_assoc]
    have hincl : t ≫ pK.pinning.inclusion.hom.hom =
        (t ≫ (CommGroupScheme.groupHom pK.torusIso.hom).hom.hom) ≫
          ((GroupScheme.baseChange bc).map p.inclusion).hom.hom := by
      rw [← pK.inclusion_eq, Category.assoc]
      rfl
    have hchar : VectorGroup.charValue (pK.pinning.rootDatum.root a) T t =
        VectorGroup.charValue
          (characterLattice.baseChange bc p.torus (p.rootDatum.root (pK.indexEquiv a))) T
          (t ≫ (CommGroupScheme.groupHom pK.torusIso.hom).hom.hom) := by
      rw [hroot]
      simp only [VectorGroup.charValue, Category.assoc]
      rfl
    rw [hincl, hchar]
    exact x.fieldBaseChangeHom_torus_equivariant (F := K) T _ c

variable {pK} in
/-- Scalar extension of rational points sends the point of a root parametrization of `p` with
parameter `c` to the point of its scalar extension with parameter `c` regarded in `K`. -/
theorem rationalExtend_rationalPoint {a : pK.pinning.rootIndex}
    (x : p.RootParametrization (pK.indexEquiv a)) (c : k) :
    rationalExtend k K G (x.rationalPoint c) =
      (rootParametrization x).rationalPoint (algebraMap k K c) := by
  rw [rationalExtend_eq_baseChangeBasePoint]
  exact baseChangeBasePoint_scalarPoint_comp x.hom c

variable {pK} in
/-- The scalar extension of a normalized simple-root parametrization of `p` at the simple root
corresponding to `a` is a normalized simple-root parametrization of the base-changed pinning. -/
def normalizedRootParametrization {a : pK.pinning.base.support}
    (x : p.NormalizedRootParametrization (pK.simpleEquiv a)) :
    pK.pinning.NormalizedRootParametrization a where
  hom := x.fieldBaseChangeHom (F := K)
  represents := (rootParametrization (a := a.val) x.toRootParametrization).represents
  isClosedSubgroup := (rootParametrization (a := a.val) x.toRootParametrization).isClosedSubgroup
  torus_equivariant :=
    (rootParametrization (a := a.val) x.toRootParametrization).torus_equivariant
  derivative := by
    rw [pK.rootVector_eq a]
    exact x.fieldBaseChangeHom_derivative (F := K)

/-- The correspondence of root indices of a base change commutes with the reflections:
`e (s_i j) = s_{e i} (e j)`. -/
theorem indexEquiv_reflectionPerm (i j : pK.pinning.rootIndex) :
    pK.indexEquiv (pK.pinning.rootDatum.reflectionPerm i j) =
      p.rootDatum.reflectionPerm (pK.indexEquiv i) (pK.indexEquiv j) := by
  have hpair : pK.pinning.rootDatum.pairing j i =
      p.rootDatum.pairing (pK.indexEquiv j) (pK.indexEquiv i) := by
    rw [← RootPairing.root_coroot_eq_pairing, ← RootPairing.root_coroot_eq_pairing,
      pK.pinning.isRootDatum.1, p.isRootDatum.1, ← latticePairing_congr pK.torusIso,
      pK.root_eq, pK.coroot_eq, latticePairing_baseChange]
  have hcongr : ∀ (x y : characterLattice pK.pinning.torus) (n : ℤ),
      characterLattice.congr pK.torusIso (x - n • y) =
        characterLattice.congr pK.torusIso x - n • characterLattice.congr pK.torusIso y :=
    fun x y n => ((characterLattice.congr pK.torusIso).toAddMonoidHom.map_sub x (n • y)).trans
      (congrArg _ (AddMonoidHom.map_zsmul
        (f := (characterLattice.congr pK.torusIso).toAddMonoidHom) (g := y) (n := n)))
  have hbc : ∀ (x y : characterLattice p.torus) (n : ℤ),
      characterLattice.baseChange (baseMap k K) p.torus (x - n • y) =
        characterLattice.baseChange (baseMap k K) p.torus x -
          n • characterLattice.baseChange (baseMap k K) p.torus y :=
    fun x y n => ((characterLattice.baseChange (baseMap k K) p.torus).map_sub x (n • y)).trans
      (congrArg _ (AddMonoidHom.map_zsmul (f := characterLattice.baseChange (baseMap k K) p.torus)
        (g := y) (n := n)))
  apply p.rootDatum.root.injective
  apply (p.isSplitTorus.characterLattice_baseChange_bijective (baseMap k K) p.torus).injective
  rw [← pK.root_eq, RootPairing.root_reflectionPerm, RootPairing.root_reflectionPerm,
    RootPairing.reflection_apply_root, RootPairing.reflection_apply_root, hcongr, hbc,
    pK.root_eq, pK.root_eq, hpair]

/-- Scalar extension carries a rational point normalizing the pinned torus of `p` to a point
normalizing the pinned torus of the base-changed pinning. -/
theorem rationalExtend_mem_normalizerPoints {n : rationalPoints G}
    (hn : n ∈ normalizerPoints p.inclusion) :
    rationalExtend k K G n ∈ normalizerPoints pK.pinning.inclusion := by
  have hsq : pK.pinning.inclusion ≫ (CategoryTheory.Iso.refl (baseChanged k K G)).hom =
      CommGroupScheme.groupHom pK.torusIso.hom ≫ p.baseChangeInclusion K := by
    rw [CategoryTheory.Iso.refl_hom, Category.comp_id, pK.inclusion_eq]
  have h := (normalizerPointsFieldExtend (K := K) p.inclusion ⟨n, hn⟩).property
  have h' := (mem_normalizerPoints_transport_iff pK.torusIso (CategoryTheory.Iso.refl _) hsq
    (rationalExtend k K G n)).mp
  simp only [CategoryTheory.Iso.refl_hom, Grp.id_hom_hom, Category.comp_id] at h'
  exact h' h

end Langlands.GroupScheme.SplitPinning.BaseChange

namespace Langlands.GroupScheme.SplitExistence.ChevalleyData.ChevGroup

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}
  {D : ChevalleyData P b} [Finite J] [P.IsReduced] {k : Type u} [Field k] (G : D.ChevGroup k)

/-- The simple Weyl point `n_i = u_i(1) u_{-i}(-1) u_i(1)` is the Weyl word `w_i(1)`. -/
theorem weylPoint_eq_steinbergW (i : b.support) : G.weylPoint i = G.steinbergW i 1 := by
  simp only [steinbergW, steinbergX_simple, steinbergX_opposite_simple, Units.val_one, inv_one]
  apply G.mono_i.right_cancellation
  apply (GeneralLinear.pointsEquiv (Fin D.n) (CommRingCat.of k) _).injective
  rw [MonObj.mul_comp, MonObj.mul_comp, map_mul, map_mul, pointsEquiv_weylPoint]
  simp only [pointsEquiv_rootPt]
  rw [D.φ_sl2Weyl_eq]
  simp only [map_one, map_neg, negIndex_apply]

end Langlands.GroupScheme.SplitExistence.ChevalleyData.ChevGroup

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence

local instance pinnedCharacterFinite {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] (p : SplitPinning G) :
    Module.Finite ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2

local instance pinnedCharacterFree {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] (p : SplitPinning G) :
    Module.Free ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1

local instance pinnedReduced {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] (p : SplitPinning G) :
    p.rootDatum.IsReduced :=
  p.isReduced

local instance modelAffineHom {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum J X Y} {b : P.Base} {D : ChevalleyData P b} {k : Type u} [Field k]
    (M : D.ChevGroup k) : IsAffineHom M.H.X.hom :=
  M.affine

local instance modelAffine {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum J X Y} {b : P.Base} {D : ChevalleyData P b} {k : Type u} [Field k]
    (M : D.ChevGroup k) : IsAffine M.H.X.left :=
  isAffine_of_isAffineHom M.H.X.hom

local instance modelSmooth {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum J X Y} {b : P.Base} {D : ChevalleyData P b} {k : Type u} [Field k]
    (M : D.ChevGroup k) : Smooth M.H.X.hom :=
  M.smooth

section Pinned

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

variable {D : ChevalleyLieData p.rootDatum p.base} (M : D.toChevalleyData.ChevGroup k)

/-- The signed root points at a fixed root are injective in the parameter. -/
theorem pinnedSteinbergRoot_injective (a : p.rootIndex) :
    Function.Injective (pinnedSteinbergRoot p M a) := by
  intro s t h
  rw [pinnedSteinbergRoot_eq_rationalPoint, pinnedSteinbergRoot_eq_rationalPoint] at h
  have hσ : ((D.toChevalleyData.steinbergSign a : ℤ) : k) ≠ 0 := by
    rcases Int.units_eq_one_or (D.toChevalleyData.steinbergSign a) with h | h <;> simp [h]
  exact mul_left_cancel₀ hσ ((p.chevalleyRootParametrization M a).rationalPoint_injective h)

/-- The signed root point at parameter `0` is the identity. -/
theorem pinnedSteinbergRoot_zero (a : p.rootIndex) : pinnedSteinbergRoot p M a 0 = 1 := by
  rw [pinnedSteinbergRoot, ChevalleyData.ChevGroup.steinbergX_zero, map_one]

/-- The signed root points at `a` lie in the root subgroup of the pinning at `a`. -/
theorem pinnedSteinbergRoot_mem (a : p.rootIndex) (t : k) :
    pinnedSteinbergRoot p M a t ∈
      (RelativeRoot.subgroup p.inclusion (p.rootDatum.root a)).carrier (Over.mk (𝟙 _)) := by
  rw [pinnedSteinbergRoot_eq_rationalPoint]
  exact (p.chevalleyRootParametrization M a).rationalPoint_mem _

/-- The image of the Weyl word `w_a(d) = x_a(d) x_{-a}(-d⁻¹) x_a(d)` of the Chevalley model in
the supplied group. -/
theorem map_steinbergW (a : p.rootIndex) (d : kˣ) :
    rationalPoints.map (p.chevalleyIso M).groupIso.hom (M.steinbergW a d) =
      pinnedSteinbergRoot p M a d *
        pinnedSteinbergRoot p M (p.rootDatum.reflectionPerm a a) (-((d⁻¹ : kˣ) : k)) *
        pinnedSteinbergRoot p M a d := by
  rw [ChevalleyData.ChevGroup.steinbergW, map_mul, map_mul]
  rfl

/-- The image of a Weyl word normalizes the pinned torus. -/
theorem map_steinbergW_mem_normalizerPoints (a : p.rootIndex) (d : kˣ) :
    rationalPoints.map (p.chevalleyIso M).groupIso.hom (M.steinbergW a d) ∈
      normalizerPoints p.inclusion :=
  (mem_normalizerPoints_transport_iff (p.chevalleyIso M).torusIso (p.chevalleyIso M).groupIso
    (p.chevalleyIso_square M) (M.steinbergW a d)).mpr (M.steinbergW_mem_normalizerPoints a d)

/-- Conjugation by the image of the simple Weyl word `w_i(1)` carries the signed root points at
`b` to those at `s_i b`, up to a sign depending only on `i` and `b`. -/
theorem exists_map_steinbergW_conj (i : p.base.support) (b : p.rootIndex) :
    ∃ e₀ : ℤˣ, ∀ t : k,
      rationalPoints.map (p.chevalleyIso M).groupIso.hom (M.steinbergW i 1) *
          pinnedSteinbergRoot p M b t *
          (rationalPoints.map (p.chevalleyIso M).groupIso.hom (M.steinbergW i 1))⁻¹ =
        pinnedSteinbergRoot p M (p.rootDatum.reflectionPerm i b) (((e₀ : ℤ) : k) * t) := by
  obtain ⟨ε, hε⟩ := M.exists_weylPoint_conj_rootPt i b
  refine ⟨D.toChevalleyData.steinbergSign (p.rootDatum.reflectionPerm i b) * ε *
    D.toChevalleyData.steinbergSign b, fun t => ?_⟩
  rw [← M.weylPoint_eq_steinbergW i, pinnedSteinbergRoot, pinnedSteinbergRoot, ← map_inv,
    ← map_mul, ← map_mul, ChevalleyData.ChevGroup.steinbergX,
    ChevalleyData.ChevGroup.steinbergX, hε]
  congr 2
  rcases Int.units_eq_one_or (D.toChevalleyData.steinbergSign (p.rootDatum.reflectionPerm i b))
    with h | h <;> simp [h] <;> ring

end Pinned

section BaseChange

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] {p : SplitPinning G}
  {D : ChevalleyLieData p.rootDatum p.base} (M : D.toChevalleyData.ChevGroup k)
  (pK : p.BaseChange K) {DK : ChevalleyLieData pK.pinning.rootDatum pK.pinning.base}
  (MK : DK.toChevalleyData.ChevGroup K)

/-- Scalar extension carries the signed root points of `M` at the root corresponding to `a` to
the signed root points of `M_K` at `a`, up to a scale `c ∈ Kˣ` depending only on `a`. -/
theorem exists_rationalExtend_pinnedSteinbergRoot (a : pK.pinning.rootIndex) :
    ∃ c : Kˣ, ∀ t : k, rationalExtend k K G (pinnedSteinbergRoot p M (pK.indexEquiv a) t) =
      pinnedSteinbergRoot pK.pinning MK a ((c : K) * algebraMap k K t) := by
  obtain ⟨cs, hcs, hz⟩ : ∃ cs : K, cs ≠ 0 ∧ ∀ s : K,
      (SplitPinning.BaseChange.rootParametrization (pK := pK) (a := a)
        (p.chevalleyRootParametrization M (pK.indexEquiv a))).rationalPoint s =
      (pK.pinning.chevalleyRootParametrization MK a).rationalPoint (s * cs) :=
    ⟨_, SplitPinning.RootParametrization.comparisonScalar_ne_zero _ _,
      SplitPinning.RootParametrization.rationalPoint_eq_comparisonScalar _ _⟩
  refine ⟨ChevalleyData.signUnit (DK.toChevalleyData.steinbergSign a) *
    ChevalleyData.signUnit (D.toChevalleyData.steinbergSign (pK.indexEquiv a)) *
      Units.mk0 cs hcs, fun t => ?_⟩
  rw [pinnedSteinbergRoot_eq_rationalPoint, SplitPinning.BaseChange.rationalExtend_rationalPoint,
    hz, pinnedSteinbergRoot_eq_rationalPoint]
  congr 1
  have hτ : ((DK.toChevalleyData.steinbergSign a : ℤ) : K) *
      ((DK.toChevalleyData.steinbergSign a : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  simp only [Units.val_mul, ChevalleyData.coe_signUnit, Units.val_mk0, map_mul, map_intCast]
  linear_combination
    (-(((D.toChevalleyData.steinbergSign (pK.indexEquiv a) : ℤ) : K) * cs *
      algebraMap k K t)) * hτ

/-- On a simple root the scale is `1`: scalar extension carries the signed root point of `M` to
that of `M_K` with the same parameter. -/
theorem rationalExtend_pinnedSteinbergRoot_simple (a : pK.pinning.base.support) (t : k) :
    rationalExtend k K G (pinnedSteinbergRoot p M (pK.indexEquiv a) t) =
      pinnedSteinbergRoot pK.pinning MK a (algebraMap k K t) := by
  have h := pinnedSteinbergRoot_simple p M (pK.simpleEquiv a)
    (p.chevalleyNormalizedRootParametrization M (pK.simpleEquiv a)) t
  change rationalExtend k K G (pinnedSteinbergRoot p M (pK.simpleEquiv a) t) = _
  rw [h, SplitPinning.BaseChange.rationalExtend_rationalPoint (a := a.val),
    pinnedSteinbergRoot_simple pK.pinning MK a
      (SplitPinning.BaseChange.normalizedRootParametrization
        (p.chevalleyNormalizedRootParametrization M (pK.simpleEquiv a)))]
  rfl

variable {M pK MK} {c : pK.pinning.rootIndex → Kˣ}
  (hc : ∀ a t, rationalExtend k K G (pinnedSteinbergRoot p M (pK.indexEquiv a) t) =
    pinnedSteinbergRoot pK.pinning MK a ((c a : K) * algebraMap k K t))
include hc

/-- The scales of opposite roots are inverse to each other. Both the scalar extension of the
Weyl word `w_{a}(1)` of `M` and the Weyl word `w_a(c_{-a}⁻¹)` of `M_K` are products
`x_a(·) x_{-a}(-c_{-a}) x_a(·)` normalizing the pinned torus, so their outer factors agree by
uniqueness of normalizing opposite factor pairs. -/
theorem scale_reflectionPerm_self (a : pK.pinning.rootIndex) :
    c (pK.pinning.rootDatum.reflectionPerm a a) = (c a)⁻¹ := by
  have : Mono pK.pinning.inclusion.hom.hom.left := by
    have : IsClosedImmersion pK.pinning.inclusion.hom.hom.left := pK.pinning.isMaximalTorus.2.1
    infer_instance
  have hneg : -pK.pinning.rootDatum.root (pK.pinning.rootDatum.reflectionPerm a a) =
      pK.pinning.rootDatum.root a := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg]
  have hW : rationalExtend k K G (rationalPoints.map (p.chevalleyIso M).groupIso.hom
      (M.steinbergW (pK.indexEquiv a) 1)) =
      pinnedSteinbergRoot pK.pinning MK a (c a) *
        pinnedSteinbergRoot pK.pinning MK (pK.pinning.rootDatum.reflectionPerm a a)
          (-(c (pK.pinning.rootDatum.reflectionPerm a a) : K)) *
        pinnedSteinbergRoot pK.pinning MK a (c a) := by
    rw [map_steinbergW, map_mul, map_mul,
      ← SplitPinning.BaseChange.indexEquiv_reflectionPerm, hc, hc]
    simp only [Units.val_one, inv_one, map_one, map_neg, mul_one, mul_neg]
  have hn₁ := SplitPinning.BaseChange.rationalExtend_mem_normalizerPoints pK
    (map_steinbergW_mem_normalizerPoints p M (pK.indexEquiv a) 1)
  rw [hW] at hn₁
  have hn₂ := map_steinbergW_mem_normalizerPoints pK.pinning MK a
    (c (pK.pinning.rootDatum.reflectionPerm a a))⁻¹
  rw [map_steinbergW, inv_inv] at hn₂
  have hu := pinnedSteinbergRoot_mem pK.pinning MK (pK.pinning.rootDatum.reflectionPerm a a)
    (-(c (pK.pinning.rootDatum.reflectionPerm a a) : K))
  have hu1 : pinnedSteinbergRoot pK.pinning MK (pK.pinning.rootDatum.reflectionPerm a a)
      (-(c (pK.pinning.rootDatum.reflectionPerm a a) : K)) ≠ 1 := by
    rw [← pinnedSteinbergRoot_zero pK.pinning MK (pK.pinning.rootDatum.reflectionPerm a a)]
    intro h
    exact (c (pK.pinning.rootDatum.reflectionPerm a a)).ne_zero
      (neg_eq_zero.mp (pinnedSteinbergRoot_injective _ _ _ h))
  have hmem : ∀ s : K, pinnedSteinbergRoot pK.pinning MK a s ∈
      (RelativeRoot.subgroup pK.pinning.inclusion
        (-pK.pinning.rootDatum.root (pK.pinning.rootDatum.reflectionPerm a a))).carrier
          (Over.mk (𝟙 _)) := by
    intro s
    rw [hneg]
    exact pinnedSteinbergRoot_mem _ _ _ _
  have hpair := RelativeRoot.IsOppositeFactorPair.eq pK.pinning.inclusion
    pK.pinning.isSplitTorus (pK.pinning.rootDatum.ne_zero _) hu hu1
    (p := (pinnedSteinbergRoot pK.pinning MK a (c a), pinnedSteinbergRoot pK.pinning MK a (c a)))
    (q := (pinnedSteinbergRoot pK.pinning MK a ((c (pK.pinning.rootDatum.reflectionPerm a a))⁻¹ :
        Kˣ), pinnedSteinbergRoot pK.pinning MK a ((c (pK.pinning.rootDatum.reflectionPerm a a))⁻¹ :
        Kˣ)))
    ⟨hmem _, hmem _, hn₁⟩ ⟨hmem _, hmem _, hn₂⟩
  have h := pinnedSteinbergRoot_injective _ _ _ (congrArg Prod.fst hpair)
  rw [Units.ext h, inv_inv]

/-- Conjugation by simple Weyl words changes the scales only by signs. -/
theorem exists_scale_reflectionPerm (hsimple : ∀ j ∈ pK.pinning.base.support, c j = 1)
    (j : pK.pinning.rootIndex) (hj : j ∈ pK.pinning.base.support) (b : pK.pinning.rootIndex) :
    ∃ e₀ : ℤˣ, (c (pK.pinning.rootDatum.reflectionPerm j b) : K) = ((e₀ : ℤ) : K) * c b := by
  have hWj : rationalExtend k K G (rationalPoints.map (p.chevalleyIso M).groupIso.hom
      (M.steinbergW (pK.indexEquiv j) 1)) =
      rationalPoints.map (pK.pinning.chevalleyIso MK).groupIso.hom (MK.steinbergW j 1) := by
    rw [map_steinbergW, map_steinbergW, map_mul, map_mul,
      ← SplitPinning.BaseChange.indexEquiv_reflectionPerm, hc, hc,
      scale_reflectionPerm_self hc, hsimple j hj]
    simp only [Units.val_one, inv_one, map_one, map_neg, mul_one, mul_neg]
  obtain ⟨s₁, hs₁⟩ := exists_map_steinbergW_conj p M
    (pK.simpleEquiv ⟨j, hj⟩) (pK.indexEquiv b)
  obtain ⟨s₂, hs₂⟩ := exists_map_steinbergW_conj pK.pinning MK ⟨j, hj⟩ b
  have h := congrArg (rationalExtend k K G) (hs₁ 1)
  simp only [SplitPinning.BaseChange.coe_simpleEquiv] at h
  rw [map_mul, map_mul, map_inv, hWj, hc, ← SplitPinning.BaseChange.indexEquiv_reflectionPerm,
    hc, map_one, mul_one, hs₂, mul_one, map_intCast] at h
  have h' := pinnedSteinbergRoot_injective _ _ _ h
  refine ⟨s₁ * s₂, ?_⟩
  have hs : ((s₁ : ℤ) : K) * ((s₁ : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  push_cast
  linear_combination (-(((s₁ : ℤ) : K))) * h' -
    (c (pK.pinning.rootDatum.reflectionPerm j b) : K) * hs

omit hc in
variable (M pK MK) in
/-- **Signed root points under change of field.** There are signs `ε_a = ±1`, equal to `1` on the
simple roots and equal on opposite roots, such that scalar extension carries the signed root
point `x_a(t)` of `M` at the root corresponding to `a` to the signed root point `x_a(ε_a t)` of
`M_K`. -/
theorem exists_sign_rationalExtend_pinnedSteinbergRoot :
    ∃ ε : pK.pinning.rootIndex → ℤˣ,
      (∀ a ∈ pK.pinning.base.support, ε a = 1) ∧
      (∀ a, ε (pK.pinning.rootDatum.reflectionPerm a a) = ε a) ∧
      ∀ (a : pK.pinning.rootIndex) (t : k),
        rationalExtend k K G (pinnedSteinbergRoot p M (pK.indexEquiv a) t) =
          pinnedSteinbergRoot pK.pinning MK a (((ε a : ℤ) : K) * algebraMap k K t) := by
  classical
  choose c hc using exists_rationalExtend_pinnedSteinbergRoot M pK MK
  have hsimple : ∀ j ∈ pK.pinning.base.support, c j = 1 := by
    intro j hj
    have h := (hc j 1).symm.trans (rationalExtend_pinnedSteinbergRoot_simple M pK MK ⟨j, hj⟩ 1)
    have h' := pinnedSteinbergRoot_injective _ _ _ h
    simp only [map_one, mul_one] at h'
    exact Units.val_eq_one.mp h'
  have hopp := scale_reflectionPerm_self hc
  have hpm : ∀ b, (c b : K) = 1 ∨ (c b : K) = -1 := by
    intro b
    refine pK.pinning.base.induction_reflect b
      (p := fun b => (c b : K) = 1 ∨ (c b : K) = -1) ?_ ?_ ?_
    · intro b hb
      rw [hopp, Units.val_inv_eq_inv_val]
      rcases hb with h | h
      · left
        rw [h, inv_one]
      · right
        rw [h, inv_neg, inv_one]
    · intro j hj
      left
      rw [hsimple j hj, Units.val_one]
    · intro b j hb hj
      obtain ⟨e₀, he₀⟩ := exists_scale_reflectionPerm hc hsimple j hj b
      rw [he₀]
      rcases Int.units_eq_one_or e₀ with h | h <;> rcases hb with h' | h' <;> simp [h, h']
  refine ⟨fun a => if (c a : K) = 1 then 1 else -1, ?_, ?_, ?_⟩
  · intro a ha
    simp [hsimple a ha]
  · intro a
    simp only [hopp, Units.val_inv_eq_inv_val, inv_eq_one]
  · intro a t
    rw [hc a t]
    congr 2
    dsimp only
    split_ifs with h
    · simp [h]
    · rcases hpm a with h' | h'
      · exact absurd h' h
      · simp [h']

end BaseChange

/-- **Signed root points under change of field.** Proof of
`PinnedSteinbergRootBaseChangeStatement`: for every field extension `K / k`, split pinning `p`
with Chevalley model `M`, base change `pK` of `p` and Chevalley model `MK` of `pK.pinning`,
`exists_sign_rationalExtend_pinnedSteinbergRoot` supplies the signs. -/
theorem pinnedSteinbergRootBaseChange : PinnedSteinbergRootBaseChangeStatement.{u} :=
  fun _ _ _ _ _ _ _ _ _ M pK _ MK => exists_sign_rationalExtend_pinnedSteinbergRoot M pK MK

end Langlands.Covering.BrylinskiDeligne
