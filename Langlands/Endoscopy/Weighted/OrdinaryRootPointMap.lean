import Langlands.Endoscopy.Weighted.OrdinaryRootScaling
import Langlands.Endoscopy.Weighted.OrdinaryCorrectionMap
import Langlands.Endoscopy.Weighted.NormalizedReflectionScaling
import Langlands.Group.RootBaseCoxeter

/-! # Comparing pinned corrections by maps on root subgroups -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.GroupScheme.LocalSplitCell Langlands.GroupScheme.LinkedRootParametrization
open scoped CategoryTheory.MonObj MonoidalCategory

namespace Langlands.Endoscopy.Weighted

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 140000

variable {K k L : Type u} [Field K] [Field k] [Field L]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  {J : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom J.X.hom]
  (p : SplitPinning G) (q : SplitPinning H) (φ : K ≃+* k)

/-- Comparison on rational points, allowing both a change of field and
projection from a derived cover. No choice of root vectors needs to match. -/
structure RootPointMap where
  f : rationalPoints G →* rationalPoints H
  e : p.rootIndex ≃ q.rootIndex
  simple : ∀ i, i ∈ p.base.support ↔ e i ∈ q.base.support
  pairing : ∀ i j, q.rootDatum.pairing (e i) (e j) = p.rootDatum.pairing i j
  coroot : ∀ i t, f (cocharacterPoint p.inclusion (p.rootDatum.coroot i) t) =
    cocharacterPoint q.inclusion (q.rootDatum.coroot (e i)) (Units.map φ.toMonoidHom t)
  root : ∀ i y, y ∈ (RelativeRoot.subgroup p.inclusion (p.rootDatum.root i)).carrier
    (Over.mk (𝟙 _)) → f y ∈ (RelativeRoot.subgroup q.inclusion (q.rootDatum.root (e i))).carrier
      (Over.mk (𝟙 _))

namespace RootPointMap

variable {p q φ} (M : RootPointMap p q φ) {d : SplitPinning J} {ψ : k ≃+* L}

def trans (N : RootPointMap q d ψ) : RootPointMap p d (φ.trans ψ) where
  f := N.f.comp M.f
  e := M.e.trans N.e
  simple i := (M.simple i).trans (N.simple _)
  pairing i j := (N.pairing _ _).trans (M.pairing i j)
  coroot i t := by rw [MonoidHom.comp_apply, M.coroot, N.coroot]; rfl
  root i y hy := N.root _ _ (M.root i y hy)

private theorem reflected_pairing (p : SplitPinning G) (i j l : p.rootIndex) :
    p.rootDatum.pairing (p.rootDatum.reflectionPerm i j) l = p.rootDatum.pairing j l -
      p.rootDatum.pairing j i * p.rootDatum.pairing i l := by
  simp only [RootPairing.pairing, RootPairing.root', RootPairing.root_reflectionPerm,
    RootPairing.reflection_apply_root, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]

theorem reflection (i j : p.rootIndex) : M.e (p.rootDatum.reflectionPerm i j) =
    q.rootDatum.reflectionPerm (M.e i) (M.e j) := by
  have he (k : q.rootIndex) :
      q.rootDatum.pairing (M.e (p.rootDatum.reflectionPerm i j)) k =
        q.rootDatum.pairing (q.rootDatum.reflectionPerm (M.e i) (M.e j)) k := by
    obtain ⟨l, rfl⟩ := M.e.surjective k
    rw [M.pairing, reflected_pairing, reflected_pairing, M.pairing, M.pairing, M.pairing]
  have : Module.Free ℤ (characterLattice q.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite q.isSplitTorus).1
  apply (q.rootDatum.pairing_two_two_iff _ _).mp
  exact ⟨(he _).trans (q.rootDatum.pairing_same _), (he _).symm.trans (q.rootDatum.pairing_same _)⟩

open Langlands.Group.RootBase in
theorem pos (i : p.rootIndex) : p.base.IsPos i ↔ q.base.IsPos (M.e i) := by
  have : p.rootDatum.IsReduced := p.isReduced
  have : q.rootDatum.IsReduced := q.isReduced
  apply p.base.induction_reflect i (p := fun j => p.base.IsPos j ↔ q.base.IsPos (M.e j))
  · intro j hj
    rw [M.reflection, isPos_reflectionPerm_self_iff, isPos_reflectionPerm_self_iff, hj]
  · intro j hj
    exact iff_of_true (p.base.isPos_of_mem_support hj) (q.base.isPos_of_mem_support ((M.simple j).mp hj))
  · intro j l h hl
    rw [M.reflection]
    by_cases hne : j = l
    · subst l
      rw [isPos_reflectionPerm_self_iff, isPos_reflectionPerm_self_iff, h]
    have hl' := (M.simple l).mp hl
    by_cases he : p.rootDatum.reflectionPerm l j = l
    · rw [← M.reflection, he]
      exact iff_of_true (p.base.isPos_of_mem_support hl) (q.base.isPos_of_mem_support hl')
    have he' : q.rootDatum.reflectionPerm (M.e l) (M.e j) ≠ M.e l := by
      rw [← M.reflection]; exact M.e.injective.ne he
    rw [isPos_reflectionPerm_iff p.base hl hne he,
      isPos_reflectionPerm_iff q.base hl' (M.e.injective.ne hne) he', h]

def base : p.base.support ≃ q.base.support := M.e.subtypeEquiv M.simple

theorem images (a : p.base.support) : SimpleRootImages p q φ M.f a (M.base a) where
  positive := M.root _ _ (p.normalizedSimpleRootParametrizations a).unitPoint_mem
  negative y hy := by
    have he : q.rootDatum.root (M.e (p.rootDatum.reflectionPerm a a)) =
        -q.rootDatum.root (M.e a) := by
      rw [M.reflection, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
    have hs := M.root (p.rootDatum.reflectionPerm a a) y
    rw [he, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self] at hs
    exact hs hy
  coroot := M.coroot a

/-- Conjugate on the source by a torus point before taking images. -/
def adjust (t : rationalPoints p.torus.toGrp) : rationalPoints G →* rationalPoints H :=
  M.f.comp (MulAut.conj (rationalPoints.map p.inclusion t)).toMonoidHom

theorem adjust_coroot (t : rationalPoints p.torus.toGrp) (i : p.rootIndex) (x : Kˣ) :
    M.adjust t (cocharacterPoint p.inclusion (p.rootDatum.coroot i) x) =
    cocharacterPoint q.inclusion (q.rootDatum.coroot (M.e i)) (Units.map φ.toMonoidHom x) := by
  rw [← M.coroot, adjust, MonoidHom.comp_apply]
  apply congrArg M.f
  rw [p.cocharacterPoint_eq_map]
  exact ((Commute.all t _).map (rationalPoints.map p.inclusion)).mul_inv_cancel

set_option quotPrecheck false in
local notation "Z₀" => (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))

open TransferFactor

variable {c : q.base.support → ℤ} (r : KostantRootMaps q c)

theorem constant_coroot (q : SplitPinning H) (i : q.rootIndex) (x : kˣ) :
    H.constantPoint (cocharacterPoint q.inclusion (q.rootDatum.coroot i) x) Z₀ =
      cartanCoroot q i x ≫ q.inclusion.hom.hom := by
  exact PinnedRankOne.constantPoint_cocharacterPointAt q.inclusion (q.rootDatum.coroot i) x

/-- The adjusted comparison identifies every term of a corrected representative. -/
def correction [CharZero k] (t : rationalPoints p.torus.toGrp)
    (ht : ∀ a, SimpleRootComparison p r φ (M.adjust t) a (M.base a)) : CorrectionMap p r φ where
  f := (H.constantPointHom Z₀).comp (M.adjust t)
  e := M.e
  simple := M.simple
  pos := M.pos
  reflection := M.reflection
  coroot i x := by
    change H.constantPoint (M.adjust t (cocharacterPoint p.inclusion (p.rootDatum.coroot i) x)) Z₀ = _
    rw [M.adjust_coroot, constant_coroot]
  tits a := by
    change H.constantPoint (M.adjust t (p.titsNormalizerPoint a).val) Z₀ = r.simpleLift (M.base a)
    rw [(ht a).map_tits, r.simpleLift_eq_wordPoint]

theorem exists_adjustment [CharZero k] [CharZero K] [IsAlgClosed k] [IsAlgClosed K] :
    ∃ t : rationalPoints p.torus.toGrp,
      ∀ a, SimpleRootComparison p r φ (M.adjust t) a (M.base a) :=
  SimpleRootImages.exists_comparison r M.base M.images

end RootPointMap
end Langlands.Endoscopy.Weighted
