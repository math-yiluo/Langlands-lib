import Langlands.GroupScheme.Lie.SplitRootVector
import Langlands.LinearAlgebra.E8Casimir

/-! # The highest-root and negative-endpoint normalization of an `E₈` root pair -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.RootReflectionCoefficients
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme.Lie

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] [CharZero k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "V" => Additive (lieKernel G k)

/-- Two Killing-orthogonal nonzero split root vectors with nonzero bracket
admit a common `E₈` pinning in which the first lies on the highest-root line
and the second lies on the negative long-endpoint line. -/
theorem InSplitRootLine.exists_typeE8_highest_and_negativeEndpoint (hG : IsSemisimple G)
    (p : SplitPinning G) (e : p.base.support ≃ Fin 8)
    (hE : ∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (e a) (e b))
    {x y : V} (hx : InSplitRootLine x) (hy : InSplitRootLine y)
    (hxy : ⁅x, y⁆ ≠ 0) (hK : killingForm k V x y = 0) :
    ∃ (q : SplitPinning G) (f : q.base.support ≃ Fin 8) (r : q.rootIndex),
      (∀ a b, q.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (f a) (f b)) ∧
      (∀ i : Fin 8, q.rootDatum.pairing r (f.symm i).val = if i = 7 then 1 else 0) ∧
      x ∈ weightSpace q.inclusion (q.rootDatum.root r) ∧
      y ∈ weightSpace q.inclusion (-q.rootDatum.root (f.symm 7).val) := by
  classical
  have hEsym : ∀ i j : Fin 8, CartanMatrix.E 8 i j = CartanMatrix.E 8 j i := by decide
  have hsym (a b : p.base.support) : p.rootDatum.pairing a.val b.val =
      p.rootDatum.pairing b.val a.val := by rw [hE, hE, hEsym]
  have hx0 : x ≠ 0 := fun h => hxy (h.symm ▸ zero_lie y)
  have hy0 : y ≠ 0 := fun h => hxy (h.symm ▸ lie_zero x)
  obtain ⟨T, t, hT, ht, α, β, hα, hβ, hx', hy'⟩ := hx.exists_commonTorus hG p hsym hy hx0 hy0
  obtain ⟨hαβ, _⟩ := rootVector_lie_of_killingForm_eq_zero hG t hT ht hx' hy' hβ hx0 hy0 hxy hK
  obtain ⟨J, hJ, P, hP, hred, ⟨E⟩⟩ := p.exists_rootDatum_equiv_of_splitMaximalTorus t ht hT
  let : Finite J := hJ
  let : P.IsReduced := hred
  obtain ⟨a, ha⟩ := hP.2.1.symm ▸ hα
  obtain ⟨b, hb⟩ := hP.2.1.symm ▸ hβ
  obtain ⟨c, hc⟩ := hP.2.1.symm ▸ hαβ
  have hab : P.root c = P.root a + P.root b := by rwa [ha, hb]
  let base := p.base.map E
  let f := e.symm.trans (p.base.supportMapEquiv E)
  let s : Fin 8 → J := fun i => (f i).val
  have hcart (i j : Fin 8) : P.pairing (s i) (s j) = CartanMatrix.E 8 i j := by
    change P.pairing (E.indexEquiv (e.symm i).val) (E.indexEquiv (e.symm j).val) = _
    rw [RootPairing.Hom.pairing E.toHom, hE, e.apply_symm_apply, e.apply_symm_apply]
  have hs : ∀ i j, P.pairing i j = P.pairing j i :=
    rootDatum_pairing_symmetric_of_base P base (by
      intro i hi j hj
      obtain ⟨k, hk⟩ := f.surjective ⟨i, hi⟩
      obtain ⟨l, hl⟩ := f.surjective ⟨j, hj⟩
      have hki : s k = i := congrArg Subtype.val hk
      have hlj : s l = j := congrArg Subtype.val hl
      rw [← hki, ← hlj]
      exact (hcart k l).trans ((hEsym k l).trans (hcart l k).symm))
  have hh₁ : P.pairing c a = P.pairing a a + P.pairing b a :=
    RootPairing.pairing_eq_add_of_root_eq_add hab
  have hh₂ : P.pairing c b = P.pairing a b + P.pairing b b :=
    RootPairing.pairing_eq_add_of_root_eq_add hab
  have hh₃ : P.pairing c c = P.pairing a c + P.pairing b c :=
    RootPairing.pairing_eq_add_of_root_eq_add hab
  have hpair : P.pairing b a = -1 := by
    rw [P.pairing_same, hs a c, hs b c, hh₁, hh₂, P.pairing_same, P.pairing_same, hs a b] at hh₃
    omega
  have hsupport (i : J) (hi : i ∈ base.support) : ∃ j, s j = i := by
    obtain ⟨j, hj⟩ := f.surjective ⟨i, hi⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  obtain ⟨w, _, hwa, hwb⟩ :=
    (E8Casimir.exists_weyl_highest_and_negativeEndpoint hcart base
      (fun j => (f j).property) hsupport a).2 b hpair
  let base' := base.map w.symm
  let f' := (f.trans (base.supportMapEquiv w.symm)).symm
  let q : SplitPinning G :=
    { isConnectedReductive := hG.isConnectedReductive
      torus := T
      inclusion := t
      isSplitTorus := hT
      isMaximalTorus := ht
      rootIndex := J
      rootDatum := P
      isRootDatum := hP
      isReduced := hred
      base := base'
      pinning := RootPinning.ofSplitMaximalTorus hG.isConnectedReductive hT t ht P hP base' }
  have hind (i : Fin 8) : w.indexEquiv (f'.symm i).val = s i := by
    change w.indexEquiv (w.symm.indexEquiv (s i)) = s i
    exact w.indexEquiv.apply_symm_apply _
  have hcart' (i j : Fin 8) : P.pairing (f'.symm i).val (f'.symm j).val = CartanMatrix.E 8 i j := by
    rw [← RootPairing.Hom.pairing w.toHom, hind, hind, hcart]
  have hsum : ∀ i : Fin 8,
      (∑ j : Fin 8, E8Casimir.highestRootCoefficients j * CartanMatrix.E 8 j i) =
        if i = 7 then 1 else 0 := by decide
  have hθ (i : Fin 8) : P.pairing a (f'.symm i).val = if i = 7 then 1 else 0 := by
    rw [← RootPairing.Hom.pairing w.toHom, hind, ← RootPairing.root_coroot_eq_pairing, hwa]
    simp only [combination, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      RootPairing.root_coroot_eq_pairing, hcart, smul_eq_mul, hsum]
  have hyneg : P.root b = -P.root (f'.symm 7).val := by
    apply w.weightEquiv.injective
    change w.toHom.weightMap (P.root b) = w.toHom.weightMap (-P.root (f'.symm 7).val)
    rw [map_neg, RootPairing.Hom.root_weightMap_apply, RootPairing.Hom.root_weightMap_apply, hind, hwb]
  refine ⟨q, f', a, ?_, hθ, ha.symm ▸ hx', hyneg ▸ (hb.symm ▸ hy')⟩
  intro i j
  change P.pairing i.val j.val = CartanMatrix.E 8 (f' i) (f' j)
  simpa only [Equiv.symm_apply_apply] using hcart' (f' i) (f' j)

/-- A Killing-orthogonal pair of split root vectors with nonzero bracket can
be placed in the highest and negative long-endpoint root lines of a common
numbered `E₈` pinning. -/
def TypeE8RootPairNormalizationStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsSemisimple G →
    ∀ (p : SplitPinning G) (e : p.base.support ≃ Fin 8),
    (∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (e a) (e b)) →
    let L := Additive (lieKernel G k);
    ∀ (x y : L), InSplitRootLine x → InSplitRootLine y → ⁅x, y⁆ ≠ 0 →
      killingForm k L x y = 0 →
      ∃ (q : SplitPinning G) (f : q.base.support ≃ Fin 8) (r : q.rootIndex),
        (∀ a b, q.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (f a) (f b)) ∧
        (∀ i : Fin 8, q.rootDatum.pairing r (f.symm i).val = if i = 7 then 1 else 0) ∧
        x ∈ weightSpace q.inclusion (q.rootDatum.root r) ∧
        y ∈ weightSpace q.inclusion (-q.rootDatum.root (f.symm 7).val)

theorem typeE8RootPairNormalization : TypeE8RootPairNormalizationStatement.{u} := by
  intro k _ _ G _ _ hG p e hE
  dsimp only
  intro x y hx hy hxy hK
  exact hx.exists_typeE8_highest_and_negativeEndpoint hG p e hE hy hxy hK

end Langlands.GroupScheme.Lie
