import Langlands.Endoscopy.Weighted.FacetShiftProof
import Langlands.Endoscopy.Weighted.JointAction

/-! # Invariant displacements from positions with non-tame root values -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Wild

open Nonstandard
universe i x y

variable {D : BasedDatum.{i,x,y}} (R : Set D.I) (p : ℕ) (v : ToralPoint D ℚ)

/-- Root restrictions of rational functionals vanishing at the tame roots of `v`. -/
def directions : Submodule ℚ (R → ℚ) where
  carrier := {z | (∃ u : ToralPoint D ℚ, ∀ a : R, u (D.datum.root a) = z a) ∧
    ∀ a : R, ¬ p ∣ (v (D.datum.root a)).den → z a = 0}
  zero_mem' := ⟨⟨0, fun _ => rfl⟩, fun _ _ => rfl⟩
  add_mem' := by
    rintro z w ⟨⟨u, hu⟩, hz⟩ ⟨⟨t, ht⟩, hw⟩
    exact ⟨⟨u + t, fun a => by simp [hu a, ht a]⟩, fun a h => by simp [hz a h, hw a h]⟩
  smul_mem' := by
    rintro c z ⟨⟨u, hu⟩, hz⟩
    exact ⟨⟨c • u, fun a => by simp [hu a]⟩, fun a h => by simp [hz a h]⟩

private theorem rank_le : Module.finrank ℚ (directions R p v) ≤ Module.finrank ℤ D.X := by
  classical
  let b := Module.finBasis ℤ D.X
  let e : (Fin (Module.finrank ℤ D.X) → ℚ) ≃ₗ[ℚ] ToralPoint D ℚ := b.constr ℚ
  let : Module.Finite ℚ (ToralPoint D ℚ) := Module.Finite.equiv e
  let L : ToralPoint D ℚ →ₗ[ℚ] (R → ℚ) :=
    { toFun := fun u a => u (D.datum.root a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : directions R p v ≤ LinearMap.range L := by
    rintro z ⟨⟨u, hu⟩, -⟩
    exact ⟨u, funext hu⟩
  exact (Submodule.finrank_mono h).trans (L.finrank_range_le.trans
    (by rw [← e.finrank_eq]; simp))

/-- The substitutions that can act on root restrictions without altering the
root values modulo rationals of prime-to-`p` denominator. -/
structure Substitution (f : R → R) : Prop where
  tame : ∀ a : R, ¬ p ∣ (v (D.datum.root a) - v (D.datum.root (f a))).den
  maps : ∀ z ∈ directions R p v, z ∘ f ∈ directions R p v
  faithful : ∀ z ∈ directions R p v, (∀ a, z (f a) = 0) → ∀ a, z a = 0

/-- A common displacement, congruent to `v` on the roots. -/
structure Invariant (u : ToralPoint D ℚ) : Prop where
  vanish : ∀ a : R, ¬ p ∣ (v (D.datum.root a)).den → u (D.datum.root a) = 0
  tame : ∀ a : R, ¬ p ∣ (v (D.datum.root a) - u (D.datum.root a)).den
  fixed : ∀ f : R → R, Substitution R p v f →
    ∀ a : R, u (D.datum.root (f a)) = u (D.datum.root a)

variable {p} (hp : p.Prime)

private def actions (hp : p.Prime) : Submonoid
    (directions R p v ≃ₗ[ℚ] directions R p v) where
  carrier := {g | ∃ f : R → R,
    (∀ a : R, ¬ p ∣ (v (D.datum.root a) - v (D.datum.root (f a))).den) ∧
      ∀ z : directions R p v, ∀ a : R, (g z).val a = z.val (f a)}
  one_mem' := ⟨id, fun a => by simpa using hp.not_dvd_one, fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨f, hf, hg⟩ ⟨i, hi, hh⟩
    refine ⟨i ∘ f, fun a => ?_, fun z a => (hg (h z) a).trans (hh z (f a))⟩
    simpa only [Function.comp_apply, sub_add_sub_cancel] using primeDen_add hp (hf a) (hi (f a))

private theorem finite_actions : Finite (actions R v hp) := by
  classical
  have hex (g : actions R v hp) : ∃ f : R → R,
      ∀ z : directions R p v, ∀ a : R, (g.val z).val a = z.val (f a) := by
    obtain ⟨f, -, he⟩ := g.property
    exact ⟨f, he⟩
  choose f hf using hex
  apply Finite.of_injective f
  intro g h e
  apply Subtype.ext
  apply LinearEquiv.ext
  intro z
  apply Subtype.ext
  funext a
  rw [hf g, hf h, e]

private def actingGroup (hp : p.Prime) : Subgroup
    (directions R p v ≃ₗ[ℚ] directions R p v) where
  toSubmonoid := actions R v hp
  inv_mem' := by
    intro g hg
    let := finite_actions R v hp
    let x : actions R v hp := ⟨g, hg⟩
    have hinj : Function.Injective (fun y : actions R v hp => x * y) :=
      fun _ _ h => mul_left_cancel h
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective hinj 1
    have he : g * y.val = 1 := congrArg Subtype.val hy
    exact (inv_eq_of_mul_eq_one_right he).symm ▸ y.property

open _root_.Polynomial in
private theorem prime_power {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (hp : p.Prime) (hr : Module.finrank ℚ V + 2 ≤ p)
    (g : V ≃ₗ[ℚ] V) (hg : g ^ p = 1) : g = 1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let b := Module.finBasis ℚ V
  let T := LinearMap.toMatrixAlgEquiv b
  let φ : (V ≃ₗ[ℚ] V) →* Module.End ℚ V :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom
  let A := T (φ g)
  have hA : A ^ p = 1 := by unfold A; rw [← map_pow, ← map_pow, hg]; simp
  have hcop : IsCoprime (cyclotomic p ℚ) (minpoly ℚ A) := by
    apply (cyclotomic.irreducible_rat hp.pos).coprime_iff_not_dvd.mpr
    intro hd
    have hle := natDegree_le_of_dvd (hd.trans A.minpoly_dvd_charpoly) A.charpoly_monic.ne_zero
    rw [natDegree_cyclotomic, Nat.totient_prime hp, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin] at hle
    omega
  have hd : minpoly ℚ A ∣ cyclotomic p ℚ * (X - 1) := by
    rw [cyclotomic_prime_mul_X_sub_one, minpoly.dvd_iff]
    simp [hA]
  have hz := minpoly.dvd_iff.mp (hcop.symm.dvd_of_dvd_mul_left hd)
  have he : T (φ g) = T (φ 1) := by simpa [sub_eq_zero, A] using hz
  exact LinearEquiv.toLinearMap_injective (T.injective he)

private theorem prime_card (hr : Module.finrank ℤ D.X + 2 ≤ p) :
    ¬ p ∣ Nat.card (actingGroup R v hp) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Finite (actingGroup R v hp) := finite_actions R v hp
  intro hd
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
  have he : g.val ^ p = 1 := by
    have ho := pow_orderOf_eq_one g
    rw [hg] at ho
    rw [← Subgroup.coe_pow, ho, Subgroup.coe_one]
  have h1 : g = 1 := Subtype.ext
    (prime_power hp ((Nat.add_le_add_right (rank_le R p v) 2).trans hr) g.val he)
  exact hp.ne_one (hg.symm.trans (by rw [h1, orderOf_one]))

private theorem mem_action (f : R → R) (hf : Substitution R p v f) :
    ∃ g : actingGroup R v hp, ∀ z : directions R p v, ∀ a : R, (g.val z).val a = z.val (f a) := by
  let L : Module.End ℚ (directions R p v) :=
    { toFun := fun z => ⟨z.val ∘ f, hf.maps _ z.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective L := by
    intro z w h
    have he : ∀ a, (z - w).val (f a) = 0 := by
      intro a
      exact sub_eq_zero.mpr (congrArg (fun t : directions R p v => t.val a) h)
    exact sub_eq_zero.mp (Subtype.ext (funext (hf.faithful _ (z - w).property he)))
  exact ⟨⟨LinearEquiv.ofInjectiveEndo L hinj, f, hf.tame, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private theorem seed {N : ℕ} (hg : WaldspurgerGood N p) (hr : Module.finrank ℤ D.X ≤ N) :
    ∃ z : directions R p v, ∀ a : R, ¬ p ∣ (v (D.datum.root a) - z.val a).den := by
  let S : Set D.I := {a | a ∈ R ∧ ¬ p ∣ (v (D.datum.root a)).den}
  obtain ⟨w, hw, he⟩ := exists_tamePoint_of_tame_roots (R := S) (v := v) hg hr
    (fun a => a.property.2)
  let z : R → ℚ := fun a => (v - w) (D.datum.root a)
  have hz : z ∈ directions R p v := by
    refine ⟨⟨v - w, fun _ => rfl⟩, fun a ha => ?_⟩
    exact sub_eq_zero.mpr (he ⟨a, a.property, ha⟩).symm
  refine ⟨⟨z, hz⟩, fun a => ?_⟩
  change ¬ p ∣ (v (D.datum.root a) - (v - w) (D.datum.root a)).den
  rw [LinearMap.sub_apply, sub_sub_cancel]
  exact hw _

/-- One displacement works for all substitutions simultaneously. -/
theorem exists_invariant {N : ℕ} (hg : WaldspurgerGood N p) (hr : Module.finrank ℤ D.X ≤ N) :
    ∃ u, Invariant R p v u := by
  classical
  obtain ⟨z, hz⟩ := seed R v hg hr
  let H := actingGroup R v hg.1
  let : Finite H := finite_actions R v hg.1
  letI := Fintype.ofFinite H
  have hn : ¬ p ∣ Fintype.card H := by
    rw [← Nat.card_eq_fintype_card]
    exact prime_card R v hg.1 ((Nat.add_le_add_right hr 2).trans hg.2.1)
  let m : directions R p v := (Fintype.card H : ℚ)⁻¹ • ∑ g : H, g.val z
  have hm (g : H) : g.val m = m := by
    unfold m
    rw [map_smul, map_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun h : H => h.val z)
  obtain ⟨⟨u, hu⟩, hm0⟩ := m.property
  refine ⟨u, fun a ha => (hu a).trans (hm0 a ha), fun a => ?_, fun f hf a => ?_⟩
  · rw [hu]
    have hn0 : (Fintype.card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hav : v (D.datum.root a) - m.val a = (Fintype.card H : ℚ)⁻¹ *
        ∑ g : H, (v (D.datum.root a) - (g.val z).val a) := by
      simp only [m, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
        Submodule.coe_sum, Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn0]
    rw [hav]
    apply primeDen_mul hg.1 (primeDen_inv_nat hn)
    apply primeDen_sum hg.1
    intro g _
    obtain ⟨f, hf, he⟩ := g.property
    rw [he]
    simpa only [sub_add_sub_cancel] using primeDen_add hg.1 (hf a) (hz (f a))
  · obtain ⟨g, he⟩ := mem_action R v hg.1 f hf
    rw [hu, hu, ← he m a, hm g]

variable {R v} {u : ToralPoint D ℚ} {k : Type*} [Field k] {t : Transport R k}

/-- Transport acts among these substitutions whenever its shifts are tame. -/
theorem Invariant.index (h : Invariant R p v u) (hp : p.Prime) (hv : t.Position v)
    (hs : ∀ τ a, ¬ p ∣ (t.shift τ a).den) (τ : TameOperator k) (a : R) :
    u (D.datum.root (t.index τ a)) = u (D.datum.root a) := by
  apply h.fixed (t.index τ) _ a
  constructor
  · intro b
    rw [← hv τ b, add_sub_cancel_left]
    exact hs τ b
  · rintro z ⟨⟨w, hw⟩, hz⟩
    refine ⟨⟨w.comp (t.weight τ).toLinearMap, fun b => ?_⟩, fun b hb => hz _ ?_⟩
    · change w (t.weight τ (D.datum.root b)) = z (t.index τ b)
      rw [t.root, hw]
    · simpa only [← hv τ b, add_sub_cancel_right] using primeDen_sub hp hb (hs τ b)
  · intro z _ hz b
    simpa using hz ((t.index τ).symm b)

end Langlands.Endoscopy.Weighted.Facet.Wild
