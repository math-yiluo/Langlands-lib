import Langlands.Endoscopy.DualRootDatum
import Langlands.LinearAlgebra.RootDatumOrbitPairs
import Langlands.LinearAlgebra.SimpleReflectionWords
import Mathlib.Order.Preorder.Finite

/-! # Weyl elements without fixed coweights relative to a group of based automorphisms -/

noncomputable section

namespace Langlands.LinearAlgebra.RootDatumEllipticDescent

open Langlands.Endoscopy Langlands.LinearAlgebra.RootDatumOrbitPairs
open Langlands.LinearAlgebra.DominantTriangular Langlands.LinearAlgebra.WeylCharacter

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N}

section Aut

theorem coweightEquiv_mul_apply (a c : P.Aut) (x : N) :
    (a * c).coweightEquiv x = c.coweightEquiv (a.coweightEquiv x) := rfl

theorem inv_coweightEquiv_apply (a : P.Aut) (y : N) :
    (a⁻¹).coweightEquiv y = a.coweightEquiv.symm y := by
  conv_lhs => rw [← a.coweightEquiv.apply_symm_apply y]
  rw [← coweightEquiv_mul_apply, mul_inv_cancel]
  rfl

theorem root'_coweightEquiv_apply (a : P.Aut) (i : ι) (x : N) :
    P.root' i (a.coweightEquiv x) = P.root' (a.indexEquiv i) x := by
  have h := a.root'_coweightEquiv i (a.coweightEquiv x)
  rw [LinearEquiv.symm_apply_apply] at h
  exact h.symm

theorem coroot_indexEquiv (a : P.Aut) (j : ι) :
    P.coroot (a.indexEquiv j) = a.coweightEquiv.symm (P.coroot j) := by
  rw [LinearEquiv.eq_symm_apply, RootPairing.Equiv.coweightEquiv_apply,
    RootPairing.Hom.coroot_coweightMap_apply, _root_.Equiv.symm_apply_apply]

theorem pairing_indexEquiv (a : P.Aut) (i j : ι) :
    P.pairing (a.indexEquiv i) (a.indexEquiv j) = P.pairing i j := by
  rw [← RootPairing.root'_coroot_eq_pairing, coroot_indexEquiv, a.root'_coweightEquiv,
    RootPairing.root'_coroot_eq_pairing]

theorem isOrthogonal_indexEquiv (a : P.Aut) (i j : ι) :
    P.IsOrthogonal (a.indexEquiv i) (a.indexEquiv j) ↔ P.IsOrthogonal i j := by
  simp only [RootPairing.IsOrthogonal, pairing_indexEquiv]

theorem map_root_add (a : P.Aut) {i j k : ι} (hk : P.root k = P.root i + P.root j) :
    P.root (a.indexEquiv k) = P.root (a.indexEquiv i) + P.root (a.indexEquiv j) := by
  simp only [← a.root_weightMap_apply P P, hk, map_add]

theorem reflection_conj (a : P.Aut) (i : ι) :
    a * RootPairing.Equiv.reflection P i * a⁻¹ =
      RootPairing.Equiv.reflection P (a.indexEquiv i) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply RootPairing.Equiv.weightHom_injective P
  ext x
  exact a.weightEquiv_reflection i x

/-- The Weyl group is normal in the automorphism group. -/
theorem conj_mem_weylGroup (a : P.Aut) {w : P.Aut} (hw : w ∈ P.weylGroup) :
    a * w * a⁻¹ ∈ P.weylGroup := by
  induction hw using RootPairing.weylGroup.induction with
  | mem i =>
    rw [reflection_conj]
    exact P.reflection_mem_weylGroup _
  | one =>
    rw [mul_one, mul_inv_cancel]
    exact one_mem _
  | mul x y _ _ hx hy =>
    have h : a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) := by group
    rw [h]
    exact mul_mem hx hy

theorem reflection_coweightEquiv_apply (i : ι) (x : N) :
    (RootPairing.Equiv.reflection P i).coweightEquiv x = x - P.root' i x • P.coroot i := by
  rw [RootPairing.Equiv.reflection_coweightEquiv, RootPairing.coreflection_apply]

end Aut

section OrthogonalProduct

/-- A product of reflections in pairwise orthogonal roots acts on coweights by subtracting
all the corresponding coroot components. -/
theorem exists_orthogonal_product (O : Finset ι)
    (hO : ∀ i ∈ O, ∀ j ∈ O, i ≠ j → P.pairing i j = 0) :
    ∃ s ∈ P.weylGroup, ∀ x : N, s.coweightEquiv x = x - ∑ i ∈ O, P.root' i x • P.coroot i := by
  classical
  induction O using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, fun x => by rw [Finset.sum_empty, sub_zero]; rfl⟩
  | insert a O ha ih =>
    obtain ⟨s, hs, hsx⟩ := ih fun i hi j hj hij =>
      hO i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    refine ⟨RootPairing.Equiv.reflection P a * s,
      mul_mem (P.reflection_mem_weylGroup a) hs, fun x => ?_⟩
    rw [coweightEquiv_mul_apply, reflection_coweightEquiv_apply, map_sub, map_smul, hsx, hsx,
      Finset.sum_insert ha]
    have h0 : ∑ i ∈ O, P.root' i (P.coroot a) • P.coroot i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [RootPairing.root'_coroot_eq_pairing,
        hO i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a O)
          (fun h => ha (h ▸ hi)), zero_smul]
    rw [h0, sub_zero]
    abel

/-- Conjugating such a product by an automorphism stabilizing the index set returns it. -/
theorem orthogonal_product_conj (O : Finset ι) {s a : P.Aut}
    (hs : ∀ x : N, s.coweightEquiv x = x - ∑ i ∈ O, P.root' i x • P.coroot i)
    (ha : ∀ i, i ∈ O ↔ a.indexEquiv i ∈ O) : a * s * a⁻¹ = s := by
  apply RootPairing.Equiv.coweightHom_injective P
  apply MulOpposite.unop_injective
  refine LinearEquiv.ext fun x => ?_
  change (a * s * a⁻¹).coweightEquiv x = s.coweightEquiv x
  rw [coweightEquiv_mul_apply, coweightEquiv_mul_apply, hs, hs, inv_coweightEquiv_apply,
    map_sub, map_sum, LinearEquiv.symm_apply_apply]
  congr 1
  refine Finset.sum_equiv a.indexEquiv ha fun i _ => ?_
  rw [map_smul, root'_coweightEquiv_apply, ← coroot_indexEquiv]

end OrthogonalProduct

section Form

variable [Fintype ι]

/-- The sum of squares form `B(x, y) = ∑ᵢ ⟨αᵢ, x⟩ ⟨αᵢ, y⟩` on coweights. -/
def coForm (P : RootDatum ι M N) : LinearMap.BilinForm ℤ N :=
  ∑ i, (P.root' i).smulRight (P.root' i)

theorem coForm_apply (x y : N) : coForm P x y = ∑ i, P.root' i x * P.root' i y := by
  simp [coForm]

theorem coForm_coweightEquiv (a : P.Aut) (x y : N) :
    coForm P (a.coweightEquiv x) (a.coweightEquiv y) = coForm P x y := by
  simp only [coForm_apply, root'_coweightEquiv_apply]
  exact Fintype.sum_equiv a.indexEquiv _ _ fun _ => rfl

theorem two_mul_coForm_coroot (i : ι) (x : N) :
    2 * coForm P (P.coroot i) x = coForm P (P.coroot i) (P.coroot i) * P.root' i x := by
  have h := coForm_coweightEquiv (RootPairing.Equiv.reflection P i) (P.coroot i) x
  rw [reflection_coweightEquiv_apply, reflection_coweightEquiv_apply,
    RootPairing.root'_coroot_eq_pairing, RootPairing.pairing_same] at h
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h
  linear_combination -h

theorem coForm_coroot_self_pos (i : ι) : 0 < coForm P (P.coroot i) (P.coroot i) := by
  rw [coForm_apply]
  have h4 : P.root' i (P.coroot i) * P.root' i (P.coroot i) = 4 := by
    rw [RootPairing.root'_coroot_eq_pairing, RootPairing.pairing_same]
    norm_num
  calc (0 : ℤ) < P.root' i (P.coroot i) * P.root' i (P.coroot i) := by rw [h4]; norm_num
    _ ≤ ∑ j, P.root' j (P.coroot i) * P.root' j (P.coroot i) :=
      Finset.single_le_sum (f := fun j => P.root' j (P.coroot i) * P.root' j (P.coroot i))
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

end Form

section Descent

/-- The coweights fixed by every element of `H` and by `θ`. -/
def fixedSet (H : Subgroup P.Aut) (θ : P.Aut) : Set N :=
  {x | (∀ h ∈ H, h.coweightEquiv x = x) ∧ θ.coweightEquiv x = x}

theorem root'_eq_of_fixed {H : Subgroup P.Aut} {x : N} (hx : ∀ h ∈ H, h.coweightEquiv x = x)
    {h : P.Aut} (hh : h ∈ H) (k : ι) : P.root' (h.indexEquiv k) x = P.root' k x := by
  rw [← root'_coweightEquiv_apply, hx h hh]

variable [Finite ι]

/-- One step of the descent: composing with the product of the reflections in a pairwise
orthogonal `H`-orbit of roots which is not orthogonal to a fixed vector kills that orbit
on the new fixed set. -/
theorem descent_step (H : Subgroup P.Aut) (θ : P.Aut) (k : ι) (O : Finset ι)
    (hOk : ∀ j, j ∈ O ↔ ∃ h ∈ H, h.indexEquiv k = j)
    (hO : ∀ i ∈ O, ∀ j ∈ O, i ≠ j → P.pairing i j = 0)
    {v : N} (hv : v ∈ fixedSet H θ) (hvk : P.root' k v ≠ 0) :
    ∃ s ∈ P.weylGroup, (∀ h ∈ H, Commute s h) ∧
      ∀ x ∈ fixedSet H (s * θ), x ∈ fixedSet H θ ∧ P.root' k x = 0 := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨s, hsW, hs⟩ := exists_orthogonal_product O hO
  refine ⟨s, hsW, fun h hh => ?_, fun x hx => ?_⟩
  · have hstab : ∀ i, i ∈ O ↔ h.indexEquiv i ∈ O := by
      intro i
      rw [hOk, hOk]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨h * g, mul_mem hh hg, rfl⟩
      · rintro ⟨g, hg, hgi⟩
        refine ⟨h⁻¹ * g, mul_mem (inv_mem hh) hg, ?_⟩
        change h.indexEquiv.symm (g.indexEquiv k) = i
        rw [hgi, _root_.Equiv.symm_apply_apply]
    exact (mul_inv_eq_iff_eq_mul.mp (orthogonal_product_conj O hs hstab)).symm
  · have hxH := hx.1
    have hθs : θ.coweightEquiv (s.coweightEquiv x) = x := hx.2
    have hconst : ∀ y : N, (∀ h ∈ H, h.coweightEquiv y = y) →
        ∀ i ∈ O, P.root' i y = P.root' k y := by
      intro y hy i hi
      obtain ⟨h, hh, rfl⟩ := (hOk i).mp hi
      exact root'_eq_of_fixed hy hh k
    have hkO : k ∈ O := (hOk k).mpr ⟨1, one_mem _, rfl⟩
    set S := ∑ i ∈ O, P.coroot i with hS
    have hsx : s.coweightEquiv x = x - P.root' k x • S := by
      rw [hs, hS, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [hconst x hxH i hi]
    set t := P.root' k x with ht_def
    have h1 : θ.coweightEquiv x = x + t • θ.coweightEquiv S := by
      rw [hsx, map_sub, map_smul, sub_eq_iff_eq_add] at hθs
      exact hθs
    have h2 : coForm P (θ.coweightEquiv x) v = coForm P x v := by
      conv_lhs => rw [← hv.2]
      exact coForm_coweightEquiv θ x v
    have h3 : coForm P (θ.coweightEquiv S) v = coForm P S v := by
      conv_lhs => rw [← hv.2]
      exact coForm_coweightEquiv θ S v
    have h4 : t * coForm P S v = 0 := by
      rw [h1, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        h3] at h2
      linarith
    have h5 : 2 * coForm P S v =
        (∑ i ∈ O, coForm P (P.coroot i) (P.coroot i)) * P.root' k v := by
      rw [hS, map_sum, LinearMap.sum_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [two_mul_coForm_coroot, hconst v hv.1 i hi]
    have h6 : 0 < ∑ i ∈ O, coForm P (P.coroot i) (P.coroot i) :=
      Finset.sum_pos (fun i _ => coForm_coroot_self_pos i) ⟨k, hkO⟩
    have ht : t = 0 := by
      have h7 : t * ((∑ i ∈ O, coForm P (P.coroot i) (P.coroot i)) * P.root' k v) = 0 := by
        rw [← h5]
        linear_combination 2 * h4
      rcases mul_eq_zero.mp h7 with h | h
      · exact h
      · exact absurd h (mul_ne_zero h6.ne' hvk)
    refine ⟨⟨hxH, ?_⟩, ht⟩
    rw [h1, ht, zero_smul, add_zero]

/-- Iterating the descent step: if every nonzero `H`-fixed coweight is detected by a pairwise
orthogonal `H`-orbit of roots, some Weyl element commuting with `H` leaves no nonzero
`H`-fixed coweight fixed after composition with `θ`. -/
theorem exists_weyl_of_orbits (H : Subgroup P.Aut)
    (horb : ∀ v : N, v ≠ 0 → (∀ h ∈ H, h.coweightEquiv v = v) →
      ∃ (k : ι) (O : Finset ι), (∀ j, j ∈ O ↔ ∃ h ∈ H, h.indexEquiv k = j) ∧
        (∀ i ∈ O, ∀ j ∈ O, i ≠ j → P.pairing i j = 0) ∧ P.root' k v ≠ 0)
    (θ : P.Aut) :
    ∃ w ∈ P.weylGroup, (∀ h ∈ H, Commute w h) ∧ ∀ x ∈ fixedSet H (w * θ), x = 0 := by
  classical
  suffices hsuff : ∀ n : ℕ, ∀ θ : P.Aut,
      {i | ∃ x ∈ fixedSet H θ, P.root' i x ≠ 0}.ncard = n →
      ∃ w ∈ P.weylGroup, (∀ h ∈ H, Commute w h) ∧ ∀ x ∈ fixedSet H (w * θ), x = 0 from
    hsuff _ θ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro θ hn
  by_cases h0 : ∀ x ∈ fixedSet H θ, x = 0
  · exact ⟨1, one_mem _, fun h _ => Commute.one_left h, by rwa [one_mul]⟩
  push Not at h0
  obtain ⟨v, hv, hv0⟩ := h0
  obtain ⟨k, O, hOk, hO, hvk⟩ := horb v hv0 hv.1
  obtain ⟨s, hsW, hsH, hsF⟩ := descent_step H θ k O hOk hO hv hvk
  have hlt : {i | ∃ x ∈ fixedSet H (s * θ), P.root' i x ≠ 0}.ncard < n := by
    rw [← hn]
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    refine ⟨fun i ⟨x, hx, hix⟩ => ⟨x, (hsF x hx).1, hix⟩, fun hsub => ?_⟩
    obtain ⟨x, hx, hkx⟩ := hsub ⟨v, hv, hvk⟩
    exact hkx (hsF x hx).2
  obtain ⟨w, hwW, hwH, hw⟩ := ih _ hlt (s * θ) rfl
  refine ⟨w * s, mul_mem hwW hsW, fun h hh => (hwH h hh).mul_left (hsH h hh), ?_⟩
  rwa [mul_assoc]

end Descent

section Orbits

/-- A nonzero coweight on which all roots do not vanish pairs nontrivially with a simple
root. -/
theorem exists_simple_ne_zero (b : P.Base)
    (hsep : ∀ ν : N, (∀ i, P.root' i ν = 0) → ν = 0) {v : N} (hv0 : v ≠ 0) :
    ∃ a ∈ b.support, P.root' a v ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hv0
  apply hsep
  intro i
  let f : M →+ ℤ := (P.toLinearMap.flip v).toAddMonoidHom
  have hle : AddSubmonoid.closure (P.root '' b.support) ≤ (AddMonoidHom.ker f).toAddSubmonoid := by
    rw [AddSubmonoid.closure_le]
    rintro _ ⟨a, ha, rfl⟩
    exact hcon a ha
  rcases b.root_mem_or_neg_mem i with h | h
  · exact hle h
  · have h' : f (-P.root i) = 0 := hle h
    rw [map_neg, neg_eq_zero] at h'
    exact h'

variable [Finite ι]

/-- The permutation action of a group of based automorphisms on the simple roots. -/
def basedPerm (b : P.Base) (H : Subgroup P.Aut) (hH : H ≤ basedAutomorphisms P b) :
    H →* _root_.Equiv.Perm b.support where
  toFun h := _root_.Equiv.Perm.subtypePerm h.val.indexEquiv fun i => (hH h.prop i).symm
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- For a group `H` of based automorphisms and a nonzero `H`-fixed coweight, some root
pairs nontrivially with the coweight and is orthogonal to all the other roots of its
`H`-orbit. -/
theorem exists_orbit_root (b : P.Base) (H : Subgroup P.Aut) (hH : H ≤ basedAutomorphisms P b)
    {v : N} (hv : ∀ h ∈ H, h.coweightEquiv v = v) {a : ι} (ha : a ∈ b.support)
    (hav : P.root' a v ≠ 0) :
    ∃ k, P.root' k v ≠ 0 ∧ ∀ h ∈ H, h.indexEquiv k ≠ k → P.pairing k (h.indexEquiv k) = 0 := by
  classical
  have hρ : IsPairingCompatible b (basedPerm b H hH) :=
    fun γ => ⟨γ.val.indexEquiv, pairing_indexEquiv γ.val, fun _ => rfl⟩
  have uniq : ∀ x ∈ b.support, ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁.indexEquiv x ≠ x →
      h₂.indexEquiv x ≠ x → ¬ P.IsOrthogonal x (h₁.indexEquiv x) →
      ¬ P.IsOrthogonal x (h₂.indexEquiv x) → h₁.indexEquiv x = h₂.indexEquiv x := by
    intro x hx h₁ hh₁ h₂ hh₂ n₁ n₂ o₁ o₂
    exact congrArg Subtype.val (eq_of_not_isOrthogonal hρ ⟨x, hx⟩ (γ := ⟨h₁, hh₁⟩)
      (δ := ⟨h₂, hh₂⟩) (fun e => n₁ (congrArg Subtype.val e))
      (fun e => n₂ (congrArg Subtype.val e)) o₁ o₂)
  by_cases hall : ∀ h ∈ H, h.indexEquiv a ≠ a → P.IsOrthogonal a (h.indexEquiv a)
  · exact ⟨a, hav, fun h hh hne => (hall h hh hne).1⟩
  push Not at hall
  obtain ⟨h₀, hh₀, hne₀, hno₀⟩ := hall
  obtain ⟨k, hk⟩ := exists_root_eq_add_of_not_isOrthogonal hρ ⟨a, ha⟩ (γ := ⟨h₀, hh₀⟩)
    (fun e => hne₀ (congrArg Subtype.val e)) hno₀
  set c := h₀.indexEquiv a with hc
  have hk' : P.root k = P.root a + P.root c := hk
  have hcs : c ∈ b.support := (hH hh₀ a).mp ha
  have hca' : a ≠ c := fun e => hne₀ e.symm
  have hinv : h₀⁻¹.indexEquiv c = a := by
    change h₀.indexEquiv.symm (h₀.indexEquiv a) = a
    exact _root_.Equiv.symm_apply_apply _ _
  have hac : ¬ P.IsOrthogonal c a := fun ho => hno₀ ho.symm
  have compa : ∀ g ∈ H, g.indexEquiv a ≠ a → ¬ P.IsOrthogonal a (g.indexEquiv a) →
      g.indexEquiv a = c :=
    fun g hg n o => uniq a ha g hg h₀ hh₀ n hne₀ o hno₀
  have compc : ∀ g ∈ H, g.indexEquiv c ≠ c → ¬ P.IsOrthogonal c (g.indexEquiv c) →
      g.indexEquiv c = a := by
    intro g hg n o
    rw [← hinv]
    exact uniq c hcs g hg h₀⁻¹ (inv_mem hh₀) n (by rw [hinv]; exact hca') o
      (by rw [hinv]; exact hac)
  refine ⟨k, ?_, ?_⟩
  · have hsum : P.root' k v = P.root' a v + P.root' c v := by
      change P.toLinearMap (P.root k) v = _
      rw [hk', map_add, LinearMap.add_apply]
    rw [hsum, hc, root'_eq_of_fixed hv hh₀]
    intro h0
    apply hav
    linarith
  · intro h hh hhk
    have hsum : P.root (h.indexEquiv k) = P.root (h.indexEquiv a) + P.root (h.indexEquiv c) :=
      map_root_add h hk'
    have hxy : ¬ P.IsOrthogonal (h.indexEquiv a) (h.indexEquiv c) := by
      rw [isOrthogonal_indexEquiv]
      exact hno₀
    have hxy' : h.indexEquiv a ≠ h.indexEquiv c :=
      fun e => hca' (h.indexEquiv.injective e)
    have hhc : h.indexEquiv c = (h * h₀).indexEquiv a := rfl
    have hha : h.indexEquiv a = (h * h₀⁻¹).indexEquiv c := by
      change _ = h.indexEquiv (h₀⁻¹.indexEquiv c)
      rw [hinv]
    by_cases e1 : h.indexEquiv a = a
    · exfalso
      apply hhk
      have e2 : h.indexEquiv c = c := by
        rw [hhc]
        apply compa _ (mul_mem hh hh₀)
        · rw [← hhc]
          intro e
          exact hxy' (e1.trans e.symm)
        · rw [← hhc]
          intro ho
          apply hxy
          rw [e1]
          exact ho
      apply P.root.injective
      rw [hsum, e1, e2, hk']
    by_cases e1' : h.indexEquiv a = c
    · exfalso
      apply hhk
      have e2 : h.indexEquiv c = a := by
        apply compc h hh
        · intro e
          exact hxy' (e1'.trans e.symm)
        · intro ho
          apply hxy
          rw [e1']
          exact ho
      apply P.root.injective
      rw [hsum, e1', e2, hk', add_comm]
    have o1 : P.IsOrthogonal a (h.indexEquiv a) := by
      by_contra o
      exact e1' (compa h hh e1 o)
    have o2 : P.IsOrthogonal c (h.indexEquiv a) := by
      by_contra o
      rw [hha] at o e1 e1'
      exact e1 (compc _ (mul_mem hh (inv_mem hh₀)) e1' o)
    have e3 : h.indexEquiv c ≠ a := by
      intro e
      apply hxy
      rw [e]
      exact o1.symm
    have e4 : h.indexEquiv c ≠ c := by
      intro e
      apply hxy
      rw [e]
      exact o2.symm
    have o3 : P.IsOrthogonal a (h.indexEquiv c) := by
      by_contra o
      rw [hhc] at o e3 e4
      exact e4 (compa _ (mul_mem hh hh₀) e3 o)
    have o4 : P.IsOrthogonal c (h.indexEquiv c) := by
      by_contra o
      exact e3 (compc h hh e4 o)
    have pk : ∀ j, P.pairing (h.indexEquiv k) j =
        P.pairing (h.indexEquiv a) j + P.pairing (h.indexEquiv c) j := by
      intro j
      simp only [← RootPairing.root_coroot_eq_pairing, hsum, map_add, LinearMap.add_apply]
    have pk' : ∀ j, P.pairing k j = P.pairing a j + P.pairing c j := by
      intro j
      simp only [← RootPairing.root_coroot_eq_pairing, hk', map_add, LinearMap.add_apply]
    have pa : P.pairing a (h.indexEquiv k) = 0 := by
      rw [RootPairing.pairing_eq_zero_iff', pk, o1.2, o3.2, add_zero]
    have pc : P.pairing c (h.indexEquiv k) = 0 := by
      rw [RootPairing.pairing_eq_zero_iff', pk, o2.2, o4.2, add_zero]
    rw [pk', pa, pc, add_zero]

/-- The orbit of a root whose orbit is pairwise orthogonal, as needed in the descent. -/
theorem exists_orthogonal_orbit (b : P.Base) (H : Subgroup P.Aut)
    (hH : H ≤ basedAutomorphisms P b) (hsep : ∀ ν : N, (∀ i, P.root' i ν = 0) → ν = 0)
    (v : N) (hv0 : v ≠ 0) (hv : ∀ h ∈ H, h.coweightEquiv v = v) :
    ∃ (k : ι) (O : Finset ι), (∀ j, j ∈ O ↔ ∃ h ∈ H, h.indexEquiv k = j) ∧
      (∀ i ∈ O, ∀ j ∈ O, i ≠ j → P.pairing i j = 0) ∧ P.root' k v ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨a, ha, hav⟩ := exists_simple_ne_zero b hsep hv0
  obtain ⟨k, hkv, hk⟩ := exists_orbit_root b H hH hv ha hav
  refine ⟨k, Finset.univ.filter fun j => ∃ h ∈ H, h.indexEquiv k = j,
    fun j => by simp, ?_, hkv⟩
  intro i hi j hj hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  obtain ⟨h₁, hh₁, rfl⟩ := hi
  obtain ⟨h₂, hh₂, rfl⟩ := hj
  have e : h₂.indexEquiv k = h₁.indexEquiv ((h₁⁻¹ * h₂).indexEquiv k) := by
    change _ = h₁.indexEquiv (h₁.indexEquiv.symm (h₂.indexEquiv k))
    rw [_root_.Equiv.apply_symm_apply]
  rw [e, pairing_indexEquiv]
  apply hk _ (mul_mem (inv_mem hh₁) hh₂)
  intro heq
  apply hne
  rw [e, heq]

/-- **Descent.** For a group `H` of based automorphisms of a finite root datum whose roots
separate the coweights, and any automorphism `g`, some Weyl element `w` commuting with `H`
has the property that `w * g` fixes no nonzero `H`-fixed coweight. -/
theorem exists_weyl_commute_fixed_eq_zero (b : P.Base) (H : Subgroup P.Aut)
    (hH : H ≤ basedAutomorphisms P b) (hsep : ∀ ν : N, (∀ i, P.root' i ν = 0) → ν = 0)
    (g : P.Aut) :
    ∃ w ∈ P.weylGroup, (∀ h ∈ H, Commute w h) ∧ ∀ x : N,
      (∀ h ∈ H, h.coweightEquiv x = x) → (w * g).coweightEquiv x = x → x = 0 := by
  obtain ⟨w, hw, hwH, hfix⟩ :=
    exists_weyl_of_orbits H (exists_orthogonal_orbit b H hH hsep) g
  exact ⟨w, hw, hwH, fun x hx hgx => hfix x ⟨hx, hgx⟩⟩

end Orbits

section BasedProjection

variable (b : P.Base)

private theorem index_neg (a : P.Aut) (i : ι) :
    letI := P.indexNeg
    a.indexEquiv (-i) = -a.indexEquiv i := by
  apply P.root.injective
  change P.root (a.indexEquiv (P.reflectionPerm i i)) =
    P.root (P.reflectionPerm (a.indexEquiv i) (a.indexEquiv i))
  rw [← a.root_weightMap_apply P P, P.root_reflectionPerm, P.reflection_apply_self,
    map_neg, a.root_weightMap_apply P P, P.root_reflectionPerm, P.reflection_apply_self]

variable [Finite ι]

private theorem isPos_iff_of_simple (a : P.Aut)
    (h : ∀ i ∈ b.support, b.IsPos (a.indexEquiv i)) (i : ι) :
    b.IsPos i ↔ b.IsPos (a.indexEquiv i) := by
  have hp (j : ι) (hj : b.IsPos j) : b.IsPos (a.indexEquiv j) := by
    apply hj.induction_on_add h
    exact fun _ l _ he hu hl => hu.add (h l hl) (map_root_add a he)
  refine ⟨hp i, fun hi => ?_⟩
  let := P.indexNeg
  by_contra hn
  have hn' := hp (-i) ((RootPairing.Base.IsPos.neg_iff_not b i).mpr hn)
  rw [index_neg, RootPairing.Base.IsPos.neg_iff_not] at hn'
  exact hn' hi

private theorem simple_preimage (a : P.Aut)
    (h : ∀ i, b.IsPos i ↔ b.IsPos (a.indexEquiv i)) (i : ι)
    (hi : a.indexEquiv i ∈ b.support) : i ∈ b.support := by
  have hp := (h i).mpr (b.isPos_of_mem_support hi)
  revert hi
  apply hp.induction_on_add
  · exact fun _ hj _ => hj
  · intro j k l he _ hk hl
    have ht := b.height_add (map_root_add a he)
    have ht' := b.height_one_of_mem_support hl
    have hk' : 0 < b.height (a.indexEquiv k) := (h k).mp (b.isPos_of_mem_support hk)
    have hj : 0 < b.height (a.indexEquiv j) := by
      apply (h j).mp
      exact ((h l).mpr (b.isPos_of_mem_support hl)).sub hk (eq_sub_iff_add_eq.mpr he.symm)
    omega

private theorem mem_based_iff_pos (a : P.Aut) :
    a ∈ basedAutomorphisms P b ↔ ∀ i, b.IsPos i ↔ b.IsPos (a.indexEquiv i) := by
  constructor
  · intro ha
    exact isPos_iff_of_simple b a fun i hi => b.isPos_of_mem_support ((ha i).mp hi)
  · intro h i
    refine ⟨fun hi => ?_, simple_preimage b a h i⟩
    have hinv (j : ι) : b.IsPos j ↔ b.IsPos ((a⁻¹).indexEquiv j) := by
      change b.IsPos j ↔ b.IsPos (a.indexEquiv.symm j)
      simpa only [_root_.Equiv.apply_symm_apply] using (h (a.indexEquiv.symm j)).symm
    apply simple_preimage b a⁻¹ hinv
    change a.indexEquiv.symm (a.indexEquiv i) ∈ b.support
    rwa [_root_.Equiv.symm_apply_apply]

variable [P.IsReduced]

/-- Every automorphism becomes based after multiplication by a Weyl element. -/
theorem exists_weyl_mul_mem_based (a : P.Aut) :
    ∃ w : P.weylGroup, w.val * a ∈ basedAutomorphisms P b := by
  let := P.indexNeg
  let good (w : P.weylGroup) := {i | b.IsPos i ∧ b.IsPos ((w.val * a).indexEquiv i)}
  obtain ⟨_, ⟨w, rfl⟩, hmax⟩ := (Set.range good).toFinite.exists_maximal (Set.range_nonempty good)
  let e := w.val * a
  refine ⟨w, ?_⟩
  suffices e⁻¹ ∈ basedAutomorphisms P b from inv_mem_iff.mp this
  apply (mem_based_iff_pos b e⁻¹).mpr
  apply isPos_iff_of_simple
  intro j hj
  change b.IsPos (e.indexEquiv.symm j)
  by_contra hn
  let v := RootPairing.weylGroup.ofIdx P j * w
  have hsub : good w ⊆ good v := by
    rintro i ⟨hi, he⟩
    have hne : e.indexEquiv i ≠ j := by
      intro heq
      exact hn ((e.indexEquiv.symm_apply_eq.mpr heq.symm).symm ▸ hi)
    exact ⟨hi, he.reflectionPerm hj hne⟩
  have hrev : good v ⊆ good w := hmax (Set.mem_range_self v) hsub
  have hnew : -(e.indexEquiv.symm j) ∈ good v := by
    refine ⟨(RootPairing.Base.IsPos.neg_iff_not b _).mpr hn, ?_⟩
    change b.IsPos (P.reflectionPerm j (e.indexEquiv (-(e.indexEquiv.symm j))))
    rw [index_neg, _root_.Equiv.apply_symm_apply]
    change b.IsPos (P.reflectionPerm j (P.reflectionPerm j j))
    rw [P.reflectionPerm_self]
    exact b.isPos_of_mem_support hj
  have h := (hrev hnew).2
  change b.IsPos (e.indexEquiv (-(e.indexEquiv.symm j))) at h
  rw [index_neg, _root_.Equiv.apply_symm_apply, RootPairing.Base.IsPos.neg_iff_not] at h
  exact h (b.isPos_of_mem_support hj)

omit [Finite ι] [P.IsReduced] in
private theorem weight_mem_reflectionGroup (a : P.Aut) (ha : a ∈ P.weylGroup) :
    RootPairing.Equiv.weightHom P a ∈ reflectionGroup P := by
  induction ha using RootPairing.weylGroup.induction with
  | mem i =>
    rw [RootPairing.Equiv.weightHom_apply, RootPairing.Equiv.reflection_weightEquiv]
    exact reflection_mem_reflectionGroup P i
  | one => rw [map_one]; exact one_mem _
  | mul _ _ _ _ hu hv => rw [map_mul]; exact mul_mem hu hv

/-- The only based Weyl element is the identity. -/
theorem weyl_eq_one_of_mem_based (w : P.weylGroup) (hw : w.val ∈ basedAutomorphisms P b) :
    w = 1 := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  rw [Subgroup.coe_one, map_one]
  refine eq_one_of_forall_simple b (weight_mem_reflectionGroup w.val w.property) ?_
  intro i
  rw [RootPairing.Equiv.weightHom_apply, RootPairing.Equiv.weightEquiv_apply,
    w.val.root_weightMap_apply P P]
  exact root_mem_positiveCone P b ⟨_, (hw i.val).mp i.property⟩

theorem eq_of_mem_based {x y : P.Aut} (hx : x ∈ basedAutomorphisms P b)
    (hy : y ∈ basedAutomorphisms P b) (hxy : x * y⁻¹ ∈ P.weylGroup) : x = y :=
  mul_inv_eq_one.mp
    (congrArg Subtype.val (weyl_eq_one_of_mem_based b ⟨x * y⁻¹, hxy⟩ (mul_mem hx (inv_mem hy))))

/-- The projection of the automorphism group onto the based automorphisms along the Weyl
group: `basedProj b a` is the unique based automorphism in the coset `W a`. -/
def basedProj : P.Aut →* P.Aut where
  toFun a := (exists_weyl_mul_mem_based b a).choose.val * a
  map_one' := by
    refine eq_of_mem_based b (exists_weyl_mul_mem_based b 1).choose_spec (one_mem _) ?_
    rw [inv_one, mul_one, mul_one]
    exact (exists_weyl_mul_mem_based b 1).choose.prop
  map_mul' a c := by
    refine eq_of_mem_based b (exists_weyl_mul_mem_based b (a * c)).choose_spec
      (mul_mem (exists_weyl_mul_mem_based b a).choose_spec
        (exists_weyl_mul_mem_based b c).choose_spec) ?_
    have e : (exists_weyl_mul_mem_based b (a * c)).choose.val * (a * c) *
        ((exists_weyl_mul_mem_based b a).choose.val * a *
          ((exists_weyl_mul_mem_based b c).choose.val * c))⁻¹ =
        (exists_weyl_mul_mem_based b (a * c)).choose.val *
          (a * ((exists_weyl_mul_mem_based b c).choose.val)⁻¹ * a⁻¹) *
          ((exists_weyl_mul_mem_based b a).choose.val)⁻¹ := by group
    rw [e]
    exact mul_mem (mul_mem (exists_weyl_mul_mem_based b (a * c)).choose.prop
      (conj_mem_weylGroup a (inv_mem (exists_weyl_mul_mem_based b c).choose.prop)))
      (inv_mem (exists_weyl_mul_mem_based b a).choose.prop)

theorem basedProj_mem (a : P.Aut) : basedProj b a ∈ basedAutomorphisms P b :=
  (exists_weyl_mul_mem_based b a).choose_spec

theorem basedProj_mul_inv_mem (a : P.Aut) : basedProj b a * a⁻¹ ∈ P.weylGroup := by
  change (exists_weyl_mul_mem_based b a).choose.val * a * a⁻¹ ∈ P.weylGroup
  rw [mul_inv_cancel_right]
  exact (exists_weyl_mul_mem_based b a).choose.prop

end BasedProjection

end Langlands.LinearAlgebra.RootDatumEllipticDescent
