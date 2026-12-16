import Langlands.GroupTheory.TwistCoinvariants
import Mathlib.Algebra.Group.Pi.Torsion
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Extending homomorphisms from torsion in twisted coinvariants -/

namespace Langlands.GroupTheory

universe u v w

/-- Every element mapping to a change of twist is itself a change of twist. -/
private theorem twistChange_range_eq_ker {P B : Type*} [CommGroup P] [CommGroup B]
    (σ : P ≃* P) (σB : B ≃* B) (c : P →* B)
    (hc : Function.Surjective c) (heq : ∀ h, c (σ h) = σB (c h))
    (hLang : ∀ k, c k = 1 → ∃ h, c h = 1 ∧ h * (σ h)⁻¹ = k) :
    (twistChange σ).range = ((twistClass σB).comp c).ker := by
  have compat (h : P) : c (twistChange σ h) = twistChange σB (c h) := by
    change c (h * (σ h)⁻¹) = c h * (σB (c h))⁻¹
    rw [map_mul, map_inv, heq]
  ext x
  change x ∈ (twistChange σ).range ↔ (QuotientGroup.mk (c x) : TwistCoinvariants σB) = 1
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨c h, (compat h).symm⟩
  · rintro ⟨b, hb⟩
    obtain ⟨h, rfl⟩ := hc b
    have hker : c (x / twistChange σ h) = 1 := by
      rw [map_div, compat, hb, div_self']
    obtain ⟨k, _, hk⟩ := hLang _ hker
    change twistChange σ k = x / twistChange σ h at hk
    exact ⟨k * h, by rw [map_mul, hk, div_mul_cancel]⟩

/-- In a product of a torsion-free group and a finite group, projection onto
the second factor gives a retraction onto the torsion subgroup. -/
private theorem torsion_retraction_of_prod {G X F : Type*} [CommGroup G] [CommGroup X]
    [CommGroup F] [IsMulTorsionFree X] [Finite F] (e : G ≃* X × F) :
    Finite (CommGroup.torsion G) ∧
      ∃ r : G →* CommGroup.torsion G, ∀ a : CommGroup.torsion G, r a.val = a := by
  let i : F →* G := e.symm.toMonoidHom.comp (MonoidHom.inr X F)
  let j : F →* CommGroup.torsion G := i.codRestrict _ fun y =>
    i.isOfFinOrder (isOfFinOrder_of_finite y)
  let p : G →* F := (MonoidHom.snd X F).comp e.toMonoidHom
  have h (a : CommGroup.torsion G) : j (p a.val) = a := by
    apply Subtype.ext
    apply e.injective
    change e (e.symm (1, (e a.val).2)) = e a.val
    rw [e.apply_symm_apply]
    exact Prod.ext (e.toMonoidHom.isOfFinOrder a.property).fst.eq_one'.symm rfl
  exact ⟨Finite.of_surjective j (fun a => ⟨p a.val, h a⟩), j.comp p, h⟩

private theorem fg_torsion_retraction (G : Type*) [CommGroup G] [Group.FG G] :
    Finite (CommGroup.torsion G) ∧
      ∃ r : G →* CommGroup.torsion G, ∀ a : CommGroup.torsion G, r a.val = a := by
  obtain ⟨ι, J, _, _, p, hp, n, ⟨e⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  let : ∀ i, NeZero (p i ^ n i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  exact torsion_retraction_of_prod e

/-- Passing to a finitely generated equivariant quotient with Lang-surjective
kernel preserves coinvariants. Every homomorphism from their torsion subgroup
to an abelian group extends with finite order and finite image. -/
theorem coinvariantExtension : CoinvariantExtensionStatement.{u, v, w} := by
  intro P _ B _ _ σ σB c hc heq hLang
  have hsurj : Function.Surjective ((twistClass σB).comp c) :=
    (QuotientGroup.mk'_surjective (twistChange σB).range).comp hc
  let e := QuotientGroup.liftEquiv _ hsurj (twistChange_range_eq_ker σ σB c hc heq hLang)
  have hfg : Group.FG (TwistCoinvariants σ) :=
    Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  obtain ⟨hfin, r, hr⟩ := fg_torsion_retraction (TwistCoinvariants σ)
  refine ⟨⟨e, fun _ => rfl⟩, hfg, hfin, ?_⟩
  intro D _ κ
  refine ⟨κ.comp r, ?_, ?_, fun a => congrArg κ (hr a)⟩
  · refine isOfFinOrder_iff_pow_eq_one.mpr
      ⟨Nat.card (CommGroup.torsion (TwistCoinvariants σ)), Nat.card_pos, ?_⟩
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.pow_apply, MonoidHom.comp_apply, ← map_pow, pow_card_eq_one', map_one,
      MonoidHom.one_apply]
  · exact Set.finite_coe_iff.mpr ((Set.finite_range κ).subset (Set.range_comp_subset_range r κ))

end Langlands.GroupTheory
