import Langlands.Stabilization.Descent.UnitaryEllipticity
import Langlands.Stabilization.Descent.UnitaryFrameProof
import Langlands.Stabilization.Descent.UnitaryWeylProof
import Langlands.Stabilization.Descent.ChamberFibreProof

/-! # Singularity and ellipticity in the unitary identity chart -/

noncomputable section
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Descent

open TwistedElliptic PrenormParameters StableParameters UnitaryOrbit

namespace UnitaryOrbit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {C : Chart} {F : Diagonal C} {M : Model F.A C.D}

private theorem exponents {a b : ℤ} (h : ∀ z : Kˣ, z ^ a = z ^ b) : a = b := by
  have eq := congrArg (fun z : Kˣ => (z : K)) (h (Units.mk0 2 (by norm_num)))
  apply zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num)
  apply (algebraMap ℚ K).injective
  simpa [map_zpow₀, Units.val_zpow_eq_zpow_val] using eq

private theorem opposite {i j r s : ℤ}
    (h : ∀ z, (powers i j z)⁻¹ = powers r s z) : r = -i ∧ s = -j := by
  have h₁ : -(i + j) = r + s := exponents fun z => by
    rw [zpow_neg]
    exact congrArg Prod.fst (h z)
  have h₂ : -(i - j) = r - s := exponents fun z => by
    rw [zpow_neg]
    exact congrArg Prod.snd (h z)
  omega

private theorem inversion_neg (L : Cocharacters M.coords) (hL : F.inFixedCoordinates M L)
    (w : F.A.T.weyl) (hw : w.val = MulEquiv.inv _) (y : L.Y) :
    L.weyl w y = -y := by
  obtain ⟨e, _, h, _⟩ := hL
  have hint (i j : ℤ) : L.weyl w (e (i, j)) = -e (i, j) := by
    obtain ⟨r, s, he, hp⟩ := h w i j
    have hi : ∀ z, (powers i j z)⁻¹ = powers r s z := by
      intro z
      have hz := hp z
      rw [hw] at hz
      change F.ab (F.ab.symm (powers i j z))⁻¹ = _ at hz
      rwa [map_inv, F.ab.apply_symm_apply] at hz
    obtain ⟨rfl, rfl⟩ := opposite hi
    rw [he, ← map_neg]
    simp
  have h₁ : L.weyl w (e (1, 0)) = -e (1, 0) := by simpa using hint 1 0
  have h₂ : L.weyl w (e (0, 1)) = -e (0, 1) := by simpa using hint 0 1
  obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective y
  have hd : (a, b) = a • ((1, 0) : ℚ × ℚ) + b • ((0, 1) : ℚ × ℚ) := by
    ext <;> simp
  rw [hd, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h₁, h₂]
  simp [add_comm]

/-- A connected Weyl element acting by negation kills both centres, even after
changing the representative of the pair. -/
private theorem elliptic_of_neg {k : Type} [Field k] {D : Coordinates k}
    (L : Cocharacters D) (q : Pair D) (w : D.W) (hw : w ∈ D.central q.mu)
    (hn : ∀ y, L.weyl w y = -y) :
    L.ambient = {0} ∧ L.fixedCentre q = {0} ∧ L.Elliptic q.classOf := by
  have zero (y : L.Y) (h : -y = y) : y = 0 := by
    have h₂ : (2 : ℚ) • y = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero, h]
    exact (smul_eq_zero.mp h₂).resolve_left (by norm_num)
  have ha : L.ambient = {0} := by
    ext y
    rw [Set.mem_singleton_iff]
    exact ⟨fun hy => zero y ((hn y).symm.trans (hy.1 w)), by
      rintro rfl
      simp [Cocharacters.ambient]⟩
  have hc (p : Pair D) (hp : p.classOf = q.classOf) : L.fixedCentre p = {0} := by
    obtain ⟨u, hu, _⟩ := (q.classOf_eq_iff p).mp hp.symm
    have hm := D.conjugate q.mu u w hw
    rw [hu] at hm
    ext y
    rw [Set.mem_singleton_iff]
    constructor
    · intro hy
      have he := hy.1 _ hm
      rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hn, map_neg,
        ← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one] at he
      exact zero y he
    · rintro rfl
      simp [Cocharacters.fixedCentre]
  exact ⟨ha, hc q rfl, fun p hp => (hc p hp).trans ha.symm⟩

private theorem active_of_card {B : PrenormParameters.Comparison M}
    (U : ChamberComparison B) (m : F.A.T.Target) (hc : Nat.card (M.central m) = 4) :
    ∃ a : F.A.T.OrbitRoot, a.active m := by
  obtain ⟨ν, _, _, hpos⟩ := U.induced
  by_contra h
  have hempty : U.H.positive m = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro a ha
    exact h ⟨a, ((hpos m a).mp ha).1⟩
  have hb : M.central m = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro w hw
    have hcarry : U.H.Carries w m m := ⟨U.H.fixed m w hw, by rw [hempty, Set.image_empty]⟩
    exact hcarry.equal (U.H.carries_one m) (by rw [inv_one, mul_one]; exact hw)
  rw [hb, Subgroup.card_bot] at hc
  contradiction

/-- Every normalizer representative commutes with a central lift. -/
private theorem origin_fixed (M : Model F.A C.D) (e : Origin F.A) (w : F.A.T.weyl) :
    w.val (M.present 1 e) = M.present 1 e := by
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective e
  rw [M.present_mk, one_mul]
  obtain ⟨n, hn⟩ := w.property
  obtain ⟨t, ht, _, he⟩ := hn.1 z.val
  have hz : F.A.T.incl z.val ∈ Subgroup.center (Geom C.L.group) := z.property
  rw [Subgroup.mem_center_iff.mp hz n, mul_inv_cancel_right] at ht
  rw [he, F.A.geometric.1 ht]

private theorem outside_central (q : Pair M.coords)
    (hs : ∀ w : M.coords.W, M.coords.act w q.mu = q.mu → w ∈ M.coords.central q.mu)
    (hproper : M.coords.central q.mu ≠ ⊤) : q.classOf ∉ centralClasses M.coords := by
  rintro ⟨p, hp, ⟨e, he⟩, _⟩
  obtain ⟨w, hw, _⟩ := (p.classOf_eq_iff q).mp hp
  have fixed (u : M.coords.W) : M.coords.act u p.mu = p.mu := by
    rw [he]
    exact origin_fixed M e u
  have hq : q.mu = p.mu := hw.symm.trans (fixed w)
  apply hproper
  rw [Subgroup.eq_top_iff']
  intro u
  apply hs
  rw [hq, fixed]

end UnitaryOrbit

set_option backward.isDefEq.respectTransparency false in
theorem unitaryEllipticity : UnitaryEllipticityStatement := by
  intro C F x p hx hp M B U q
  have hμ : q.mu = F.mu := (B.mu p.val).trans hp.2.1
  have hr : F.A.T.Represents (C.q x) q.mu := by
    rw [hμ]
    exact (unitaryFrame C).2 F |>.1 x hx
  obtain ⟨_, hsign, hstab, h8, h4, _⟩ := unitaryWeyl C F x hx
  have hs (w : M.coords.W) : M.coords.act w q.mu = q.mu ↔ w ∈ M.coords.central q.mu := by
    change (w : F.A.T.weyl).val q.mu = q.mu ↔ w ∈ M.central q.mu
    rw [M.central_iff _ _ hr, hμ]
    exact hstab _ (w : F.A.T.weyl).property
  have hc : Nat.card (M.central q.mu) = 4 := by
    have he : M.central q.mu = (F.A.localWeyl (C.q x)).subgroupOf F.A.T.weyl :=
      Subgroup.ext (M.central_iff _ _ hr)
    rw [he, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (F.A.localWeyl_le (C.q x))).toEquiv]
    exact h4
  have hproper : M.central q.mu ≠ ⊤ := by
    intro ht
    rw [ht, Subgroup.card_top, h8] at hc
    contradiction
  refine ⟨(U.normalized p.val).mpr p.property, ?_, active_of_card U _ hc, hc, hproper,
    outside_central q (fun w => (hs w).mp) hproper, ?_⟩
  · ext w
    rw [Set.mem_singleton_iff]
    constructor
    · intro hw
      have hcarry : U.H.Carries w q.mu q.mu := hw.1
      exact hcarry.equal (U.H.carries_one _) (by rw [inv_one, mul_one]; exact (hs w).mp hcarry.1)
    · rintro rfl
      exact U.H.aligned_one q
  · intro L hL
    have hi : MulEquiv.inv F.A.T.Target ∈ F.A.localWeyl (C.q x) := by
      refine (hsign _).mpr ⟨true, true, fun y => ?_⟩
      exact map_inv F.ab y
    let w : F.A.T.weyl := ⟨_, F.A.localWeyl_le (C.q x) hi⟩
    exact elliptic_of_neg L q w ((M.central_iff _ _ hr w).mpr hi) (inversion_neg L hL w rfl)

end Langlands.Stabilization.Descent
