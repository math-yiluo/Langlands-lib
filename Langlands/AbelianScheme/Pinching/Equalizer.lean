import Langlands.AbelianScheme.Pinching.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-! # Localization and gluing for the pinching equalizer -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace Langlands.AbelianScheme.Pinching

private abbrev res {Z : Scheme.{u}} {U V : Z.Opens} (h : V ≤ U) : Γ(Z, U) ⟶ Γ(Z, V) :=
  Z.presheaf.map (homOfLE h).op

private theorem app_res {Z Y : Scheme.{u}} (p : Z ⟶ Y) {U V : Y.Opens} (h : V ≤ U)
    (s : Γ(Y, U)) : p.app V (res h s) = res (p.preimage_mono h) (p.app U s) :=
  congr($(p.naturality (homOfLE h).op) s)

private theorem res_res {Z : Scheme.{u}} {U V W : Z.Opens} (h : V ≤ U) (h' : W ≤ V)
    (s : Γ(Z, U)) : res h' (res h s) = res (h'.trans h) s := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem numerator {Z : Scheme.{u}} {U V : Z.Opens} (hU : IsAffineOpen U) (h : V ≤ U)
    {d : Γ(Z, U)} (q : V = Z.basicOpen d) (x : Γ(Z, V)) :
    ∃ (n : ℕ) (y : Γ(Z, U)), res h y = (res h d)^n * x := by
  subst V
  exact exists_eq_pow_mul_of_isAffineOpen Z _ hU d x

private theorem pow_mul_eq_of_res_eq {Z : Scheme.{u}} {U V : Z.Opens} (hU : IsAffineOpen U)
    (h : V ≤ U) {d a b : Γ(Z, U)} (q : V = Z.basicOpen d) (e : res h a = res h b) :
    ∃ n : ℕ, d^n * a = d^n * b := by
  subst V
  have hz : res h (a - b) = 0 := by rw [map_sub, e, sub_self]
  obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen Z hU (a-b) d hz
  exact ⟨n, sub_eq_zero.mp (by simpa only [mul_sub] using hn)⟩

private theorem raise_power {A : Type*} [Monoid A] (d : A) {m n : ℕ} (h : m ≤ n) :
    d^n = d^(n-m) * d^m := by rw [← pow_add, Nat.sub_add_cancel h]

variable {Y : Scheme.{u}} {I E : Type} {β : Bool → E → I} (D : Pinching Y β)

/-- The equalizer on an affine open with affine preimages localizes to its basic opens. -/
theorem isPinchingOn_basicOpen [Fintype I] [Fintype E] {U : Y.Opens} (h : D.IsPinchingOn U)
    (hU : IsAffineOpen U) (hC : ∀ i, IsAffineOpen (D.π i ⁻¹ᵁ U))
    (hN : ∀ e, IsAffineOpen (D.N e U)) (d : Γ(Y, U)) : D.IsPinchingOn (Y.basicOpen d) := by
  classical
  let V := Y.basicOpen d
  let hV : V ≤ U := Y.basicOpen_le d
  let hc (i : I) := (D.π i).preimage_mono hV
  let hn (e : E) := D.N_mono e hV
  have unit : IsUnit (res hV d) := Y.toRingedSpace.isUnit_res_basicOpen d
  change D.IsPinchingOn V
  constructor
  · intro x x' e
    obtain ⟨n, a, ha⟩ := numerator hU hV rfl x
    obtain ⟨n', a', ha'⟩ := numerator hU hV rfl x'
    let b := d^n' * a
    let b' := d^n * a'
    have hb : res hV b = (res hV d)^(n'+n) * x := by
      dsimp only [b]
      rw [map_mul, map_pow, ha, ← mul_assoc, ← pow_add]
    have hb' : res hV b' = (res hV d)^(n'+n) * x' := by
      dsimp only [b']
      rw [map_mul, map_pow, ha', ← mul_assoc, ← pow_add, Nat.add_comm n n']
    have hcomp (i : I) : res (hc i) ((D.π i).app U b) = res (hc i) ((D.π i).app U b') := by
      have ei : (D.π i).app V x = (D.π i).app V x' := congrFun e i
      rw [← app_res (D.π i) hV, ← app_res (D.π i) hV, hb, hb']
      simp only [map_mul, ei]
    choose m hm using fun i ↦ pow_mul_eq_of_res_eq (hC i) (hc i)
      ((D.π i).preimage_basicOpen d) (hcomp i)
    let N := Finset.univ.sup m
    have H : d^N * b = d^N * b' := h.app_injective (funext fun i ↦ by
      change (D.π i).app U (d^N * b) = (D.π i).app U (d^N * b')
      have hi : m i ≤ N := Finset.le_sup (f := m) (Finset.mem_univ i)
      simp only [map_mul, map_pow]
      rw [raise_power ((D.π i).app U d) hi, mul_assoc, mul_assoc, hm i])
    have HH : res hV (d^N * b) = res hV (d^N * b') := congrArg (res hV) H
    rw [map_mul (res hV).hom (d^N) b, map_mul (res hV).hom (d^N) b', hb, hb'] at HH
    exact (unit.pow (n'+n)).mul_left_cancel ((unit.pow N).mul_left_cancel
      (by simpa only [map_pow] using HH))
  · intro g hg
    choose n a ha using fun i ↦ numerator (hC i) (hc i) ((D.π i).preimage_basicOpen d) (g i)
    let N := Finset.univ.sup n
    let b (i : I) := ((D.π i).app U d)^(N - n i) * a i
    have hb (i : I) : res (hc i) (b i) = (res (hc i) ((D.π i).app U d))^N * g i := by
      have hi : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_univ i)
      dsimp only [b]
      rw [map_mul, map_pow, ha i, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
    have hcomp (e : E) : res (hn e) (D.ev false e U (b _)) = res (hn e) (D.ev true e U (b _)) := by
      rw [← D.ev_map false e hV, ← D.ev_map true e hV, hb, hb, map_mul, map_mul,
        map_pow, map_pow, D.ev_map false e hV, D.ev_map true e hV, D.ev_app, D.ev_app, hg]
    choose m hm using fun e ↦ pow_mul_eq_of_res_eq (hN e) (hn e)
      ((D.τ e).preimage_basicOpen d) (hcomp e)
    let M := Finset.univ.sup m
    let c (i : I) := ((D.π i).app U d)^M * b i
    have hcompat (e : E) : D.ev false e U (c _) = D.ev true e U (c _) := by
      have he : m e ≤ M := Finset.le_sup (f := m) (Finset.mem_univ e)
      simp only [c, map_mul, map_pow, D.ev_app]
      rw [raise_power ((D.τ e).app U d) he, mul_assoc, mul_assoc, hm e]
    obtain ⟨y, hy⟩ := h.exists_app_eq c hcompat
    obtain ⟨x, hx⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp (unit.pow (M+N))).surjective (res hV y)
    refine ⟨x, fun i ↦ ?_⟩
    apply (((unit.pow (M+N)).map ((D.π i).app V).hom).mul_right_inj).mp
    have ei := congrArg ((D.π i).app V) hx
    rw [map_mul, app_res, hy] at ei
    dsimp only [c] at ei
    rw [map_mul, hb] at ei
    simp only [map_pow] at ei ⊢
    rw [← mul_assoc, ← pow_add, ← app_res (D.π i) hV] at ei
    exact ei

/-- An equalizer on a basis of opens is an equalizer on all opens. -/
theorem isPinching_of_basis (h : ∀ (U : Y.Opens) (x : U),
    ∃ V : Y.Opens, V ≤ U ∧ x.1 ∈ V ∧ D.IsPinchingOn V) : D.IsPinching := by
  choose V hVU hx hV using h
  have cover (U : Y.Opens) : U ≤ iSup (V U) := fun x hxU ↦ Opens.mem_iSup.mpr ⟨⟨x, hxU⟩, hx U _⟩
  have inj (U : Y.Opens) : Function.Injective fun (f : Γ(Y, U)) i ↦ (D.π i).app U f := by
    intro f g e
    refine Y.sheaf.eq_of_locally_eq' (V U) U (fun x ↦ homOfLE (hVU U x)) (cover U) f g ?_
    intro x
    change res (hVU U x) f = res (hVU U x) g
    apply (hV U x).app_injective
    funext i
    change (D.π i).app (V U x) (res (hVU U x) f) = (D.π i).app (V U x) (res (hVU U x) g)
    have ei : (D.π i).app U f = (D.π i).app U g := congrFun e i
    rw [app_res, app_res, ei]
  intro U
  refine ⟨inj U, fun g hg ↦ ?_⟩
  let g' (x : U) (i : I) := res ((D.π i).preimage_mono (hVU U x)) (g i)
  have hg' (x : U) (e : E) : D.ev false e (V U x) (g' x _) = D.ev true e (V U x) (g' x _) := by
    dsimp only [g']
    rw [D.ev_map false e (hVU U x), D.ev_map true e (hVU U x), hg]
  choose a ha using fun x ↦ (hV U x).exists_app_eq (g' x) (hg' x)
  have hcompat : TopCat.Presheaf.IsCompatible Y.presheaf (V U) a := by
    intro x y
    apply inj
    funext i
    change (D.π i).app _ (res inf_le_left (a x)) = (D.π i).app _ (res inf_le_right (a y))
    rw [app_res, app_res, ha, ha]
    dsimp only [g']
    rw [res_res, res_res]
  obtain ⟨f, hf, _⟩ := Y.sheaf.existsUnique_gluing' (V U) U (fun x ↦ homOfLE (hVU U x))
    (cover U) a hcompat
  change Γ(Y, U) at f
  refine ⟨f, fun i ↦ ?_⟩
  have hc : D.π i ⁻¹ᵁ U ≤ ⨆ x, D.π i ⁻¹ᵁ V U x := by
    rw [← (D.π i).preimage_iSup]
    exact (D.π i).preimage_mono (cover U)
  refine (D.C i).sheaf.eq_of_locally_eq' (fun x ↦ D.π i ⁻¹ᵁ V U x) _
    (fun x ↦ homOfLE ((D.π i).preimage_mono (hVU U x))) hc _ _ fun x ↦ ?_
  change res ((D.π i).preimage_mono (hVU U x)) ((D.π i).app U f) = g' x i
  rw [← app_res (D.π i) (hVU U x), show res (hVU U x) f = a x from hf x, ha]

end Langlands.AbelianScheme.Pinching
