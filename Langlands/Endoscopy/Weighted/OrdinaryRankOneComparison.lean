import Langlands.Endoscopy.Weighted.FacetSplitRootMaps
import Langlands.Endoscopy.Weighted.PinnedNormalizerWord
import Langlands.GroupScheme.Rational.SimpleRootFiberProducts
import Langlands.GroupScheme.Rational.TitsNormalizer

/-! # Determining a simple representative by its positive point and coroot -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.LocalSplitCell Langlands.GroupScheme.LinkedRootParametrization
open scoped CategoryTheory.MonObj MonoidalCategory

namespace Langlands.Endoscopy.Weighted

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (a : p.rootIndex)

namespace SimpleRootComparison

open RelativeRoot
local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
set_option quotPrecheck false
local notation "U₊" => (subgroup p.inclusion (p.rootDatum.root a)).carrier (Over.mk (𝟙 _))
local notation "U₋" => (subgroup p.inclusion (-p.rootDatum.root a)).carrier (Over.mk (𝟙 _))
local notation "h" => cocharacterPoint p.inclusion (p.rootDatum.coroot a)

private theorem inverts {x : rationalPoints G} (hx : x ∈ U₊) (hx1 : x ≠ 1)
    {q : rationalPoints G × rationalPoints G}
    (hq : IsOppositeFactorPair p.inclusion (p.rootDatum.root a) x q) (t : kˣ) :
    (q.1 * x * q.2) * h t * (q.1 * x * q.2)⁻¹ = (h t)⁻¹ := by
  let X := p.linkedRootParametrization a
  obtain ⟨c, hc⟩ := X.exists_oppositeProduct_eq hx hx1 hq
  have ht := X.pinnedData.w_one_conj_h t
  simp only [Langlands.Algebra.RankOneRelation.Data.w, inv_one] at ht
  let w := X.xmPoint (-1) * X.xpPoint 1 * X.xmPoint (-1)
  have ht' : w * h t * w⁻¹ = (h t)⁻¹ := ht
  rw [hc]
  change h c * w * h t * (h c * w)⁻¹ = _
  calc
    _ = h c * (w * h t * w⁻¹) * (h c)⁻¹ := by group
    _ = _ := by rw [ht', ← map_inv, ← map_inv, ← map_mul, ← map_mul, mul_comm c, mul_inv_cancel_right]


private theorem unique_factors (n : normalizerPoints p.inclusion)
    (hn : weylAction p.inclusion n (p.rootDatum.root a) = -p.rootDatum.root a)
    {v w v' w' : rationalPoints G} (hv : v ∈ U₋) (hw : w ∈ U₋)
    (hv' : v' ∈ U₋) (hw' : w' ∈ U₋) (he : v * n.val * w = v' * n.val * w') :
    v = v' ∧ w = w' := by
  have hf : weylAction p.inclusion n⁻¹ (-p.rootDatum.root a) = p.rootDatum.root a := by
    rw [← hn, map_inv]
    exact (weylAction p.inclusion n).symm_apply_apply _
  have hc {z : rationalPoints G} (hz : z ∈ U₋) : n.val⁻¹ * z * n.val ∈ U₊ := by
    have hs := normalizer_conj_mem p.inclusion (-p.rootDatum.root a) n⁻¹ hz
    simpa only [G.constantPoint_self, Subgroup.coe_inv, inv_inv, hf] using hs
  have hh := oppositeMultiplication_injective p.inclusion p.isSplitTorus (p.rootDatum.ne_zero a)
    (Over.mk (𝟙 _)) (a₁ := (⟨_, hc hv⟩, ⟨_, hw⟩)) (a₂ := (⟨_, hc hv'⟩, ⟨_, hw'⟩))
    (by simpa only [mul_assoc] using congrArg (n.val⁻¹ * ·) he)
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hh
  exact ⟨mul_left_cancel (mul_right_cancel (congrArg Subtype.val h₁)), congrArg Subtype.val h₂⟩

private theorem neg_conj (t : kˣ) {z : rationalPoints G} (hz : z ∈ U₋) :
    h t * z * (h t)⁻¹ ∈ U₋ := by
  let X := p.linkedRootParametrization a
  obtain ⟨c, rfl⟩ := X.exists_xmPoint_eq hz
  erw [X.pinnedData.h_xm]
  exact X.xmPoint_mem _

private theorem fixed_neg [CharZero k] {z : rationalPoints G} (hz : z ∈ U₋)
    (hf : ∀ t : kˣ, h t * z * (h t)⁻¹ = z) : z = 1 := by
  let X := p.linkedRootParametrization a
  obtain ⟨c, rfl⟩ := X.exists_xmPoint_eq hz
  let t : kˣ := Units.mk0 2 two_ne_zero
  have he : (2 : k)⁻¹ ^ 2 * c = c :=
    X.xmPoint_injective ((X.pinnedData.h_xm t c).symm.trans (hf t))
  have hc : c = 0 := by linear_combination -4 / 3 * he
  rw [hc]
  exact X.pinnedData.xm_zero

/-- Uniqueness of an opposite triple when only its action on the coroot is known. -/
theorem eq_of_inverts [CharZero k] {x : rationalPoints G} (hx : x ∈ U₊) (hx1 : x ≠ 1)
    {q : rationalPoints G × rationalPoints G}
    (hq : IsOppositeFactorPair p.inclusion (p.rootDatum.root a) x q)
    {y z : rationalPoints G} (hy : y ∈ U₋) (hz : z ∈ U₋)
    (hinv : ∀ t : kˣ, (y * x * z) * h t * (y * x * z)⁻¹ = (h t)⁻¹) :
    y * x * z = q.1 * x * q.2 := by
  let n : normalizerPoints p.inclusion := ⟨q.1 * x * q.2, hq.2.2⟩
  have hn := hq.weylAction_eq_neg p.inclusion p.isSplitTorus (p.rootDatum.ne_zero a) hx hx1
  let v := y * q.1⁻¹
  let w := q.2⁻¹ * z
  have hv : v ∈ U₋ := Subgroup.mul_mem _ hy (Subgroup.inv_mem _ hq.1)
  have hw : w ∈ U₋ := Subgroup.mul_mem _ (Subgroup.inv_mem _ hq.2.1) hz
  have he : y * x * z = v * n.val * w := by simp [v, w, n, mul_assoc]
  have hf (t : kˣ) : h t * v * (h t)⁻¹ = v ∧ h t⁻¹ * w * (h t⁻¹)⁻¹ = w := by
    have hnt : (h t)⁻¹ * n.val * (h t)⁻¹ = n.val := by
      have hs : n.val * h t = (h t)⁻¹ * n.val :=
        mul_inv_eq_iff_eq_mul.mp (inverts p a hx hx1 hq t)
      rw [← hs, mul_inv_cancel_right]
    have hm := mul_inv_eq_iff_eq_mul.mp (hinv t)
    rw [he] at hm
    apply unique_factors p a n hn (neg_conj p a t hv) (neg_conj p a t⁻¹ hw) hv hw
    rw [map_inv, inv_inv]
    calc
      _ = h t * v * ((h t)⁻¹ * n.val * (h t)⁻¹) * w * h t := by group
      _ = h t * (v * n.val * w * h t) := by rw [hnt]; group
      _ = _ := by rw [hm, mul_inv_cancel_left]
  rw [he, fixed_neg p a hv (fun t => (hf t).1),
    fixed_neg p a hw (fun t => by simpa using (hf t⁻¹).2), one_mul, mul_one]

end SimpleRootComparison

variable {K : Type u} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom H.X.hom] {p} {c : p.base.support → ℤ}
    (d : SplitPinning H) (r : KostantRootMaps p c) (φ : K ≃+* k)
    (f : rationalPoints H →* rationalPoints G) (i : d.base.support) (j : p.base.support)

/-- Point data at one simple root for identifying the pinned reflection
with the rescaled model representative. -/
structure SimpleRootComparison : Prop where
  positive : f (d.normalizedSimpleRootParametrizations i).unitPoint =
    rootPoint (r.pos j) (Over.mk (𝟙 _)) 1
  nontrivial : f (d.normalizedSimpleRootParametrizations i).unitPoint ≠ 1
  negative : ∀ y ∈ (RelativeRoot.subgroup d.inclusion (-d.rootDatum.root i)).carrier
    (Over.mk (𝟙 _)), f y ∈ (RelativeRoot.subgroup p.inclusion (-p.rootDatum.root j)).carrier
      (Over.mk (𝟙 _))
  coroot : ∀ t, f (cocharacterPoint d.inclusion (d.rootDatum.coroot i) t) =
    cocharacterPoint p.inclusion (p.rootDatum.coroot j) (Units.map φ.toMonoidHom t)

namespace SimpleRootComparison

open private PinnedWord.braid PinnedWord.gauss from Langlands.Endoscopy.Weighted.PinnedNormalizerWord

variable {d r φ f i j} [CharZero k]

private theorem word (r : KostantRootMaps p c) (j : p.base.support) :
    r.wordPoint j = rootPoint (r.neg j) (Over.mk (𝟙 _)) (-1) *
      rootPoint (r.pos j) (Over.mk (𝟙 _)) 1 * rootPoint (r.neg j) (Over.mk (𝟙 _)) (-1) := by
  let v := Units.map (secMap k).toMonoidHom (Units.mk0 2 two_ne_zero)
  have hv : v.val = 2 := map_ofNat (secMap k) 2
  let Z := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  exact PinnedWord.braid (rootPoint (r.pos j) Z) (rootPoint (r.neg j) Z)
    (cocharacterPointAt Z p.inclusion (p.rootDatum.coroot j))
    (rootPoint_add _ _) (rootPoint_add _ _) (PinnedWord.gauss r j Z) v hv
    (rootPoint_neg _ _) (rootPoint_neg _ _)

/-- The image of the representative already inverts the target coroot.
The opposite factors therefore agree with the ones from the model. -/
theorem map_tits (A : SimpleRootComparison d r φ f i j) :
    f (d.titsNormalizerPoint i).val = r.wordPoint j := by
  let X := d.normalizedSimpleRootParametrizations i
  let x := f X.unitPoint
  let y := rootPoint (r.neg j) (Over.mk (𝟙 (Spec (CommRingCat.of k)))) (-1)
  have hword : r.wordPoint j = y * x * y := by rw [word, show x = _ from A.positive]
  have hx : x ∈ (RelativeRoot.subgroup p.inclusion (p.rootDatum.root j)).carrier
      (Over.mk (𝟙 _)) := by
    rw [show x = _ from A.positive]
    exact MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant p.inclusion _ _
      (r.pos_weight j) _ (SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩)
  have hy : y ∈ (RelativeRoot.subgroup p.inclusion (-p.rootDatum.root j)).carrier
      (Over.mk (𝟙 _)) :=
    MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant p.inclusion _ _
      (r.neg_weight j) _ (SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩)
  have hq : RelativeRoot.IsOppositeFactorPair p.inclusion (p.rootDatum.root j) x (y, y) := by
    refine ⟨hy, hy, ?_⟩
    change y * x * y ∈ normalizerPoints p.inclusion
    rw [← hword]
    exact ⟨_, r.wordPoint_normalizes j⟩
  change f (X.oppositeFactorPair.1 * X.unitPoint * X.oppositeFactorPair.2) = _
  rw [map_mul, map_mul, hword]
  apply eq_of_inverts p j hx A.nontrivial hq (A.negative _ X.oppositeFactorPair_spec.1)
    (A.negative _ X.oppositeFactorPair_spec.2.1)
  intro t
  have ht := congrArg f (inverts d i X.unitPoint_mem X.unitPoint_ne_one
    X.oppositeFactorPair_spec (Units.map φ.symm.toMonoidHom t))
  have he : Units.map φ.toMonoidHom (Units.map φ.symm.toMonoidHom t) = t :=
    Units.ext (φ.apply_symm_apply _)
  simp only [map_mul, map_inv, A.coroot, he] at ht
  exact ht

end SimpleRootComparison
end Langlands.Endoscopy.Weighted
