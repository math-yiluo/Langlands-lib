import Langlands.Ngo.Counting.FiniteKernelMass
import Langlands.CategoryTheory.ActionFiberProof
import Langlands.GroupTheory.TwistQuotientProof

/-! # Counting lifts of twisted points through a finite kernel -/

namespace Langlands.Ngo.Counting

open CategoryTheory GroupoidCardinality GroupTheory

universe u v i j w

private lemma finiteImage {P : Type u} [Group P] {Q : Type v} [Group Q]
    {X : Type i} [MulAction P X] {Y : Type j} [MulAction Q Y]
    (π : P →* Q) (hπ : Function.Surjective π) (f : X → Y) (hs : Function.Surjective f)
    [∀ y : Y, Fintype {x // f x = y}] (hf : ∀ p x, f (p • x) = π p • f x)
    (h : GroupoidCardinality.IsFinite (ActionCategory P X)) :
    GroupoidCardinality.IsFinite (ActionCategory Q Y) := by
  let A := ActionCategory.objEquiv P X
  let B := ActionCategory.objEquiv Q Y
  have := h.classes
  constructor
  · infer_instance
  · let g := fun s : Skeleton (ActionCategory P X) =>
      toSkeleton (B (f ((fromSkeleton (ActionCategory P X)).obj s).back))
    apply Finite.of_surjective g
    intro s
    let y := (fromSkeleton (ActionCategory Q Y)).obj s
    obtain ⟨x, hx⟩ := hs y.back
    let e := fromSkeletonToSkeletonIso (A x)
    refine ⟨toSkeleton (A x), toSkeleton_eq_iff.mpr ⟨asIso ⟨π e.hom.hom, ?_⟩⟩⟩
    change π e.hom.hom • f ((fromSkeleton (ActionCategory P X)).obj (toSkeleton (A x))).back = y.back
    rw [← hf]
    exact (congrArg f e.hom.map_val).trans hx
  · intro y
    obtain ⟨x, hx⟩ := hs y.back
    choose t ht using hπ
    -- Each hom set into the fibre is empty or in bijection with an automorphism group.
    have hhom (z : {z // f z = y.back}) : Finite (A x ⟶ A z.val) := by
      by_cases hh : Nonempty (A x ⟶ A z.val)
      · obtain ⟨a⟩ := hh
        have := h.automorphisms (A x)
        exact Finite.of_injective _ ((Iso.refl (A x)).homCongr (asIso a).symm).injective
      · have := not_nonempty_iff.mp hh
        infer_instance
    have hfix (a : y ⟶ y) : f (t a.hom • x) = y.back := by
      rw [hf, ht, hx]
      exact a.map_val
    -- A chosen lift of the label embeds the automorphisms into a finite union of such sets.
    let g : (y ⟶ y) → Σ z : {z // f z = y.back}, A x ⟶ A z.val := fun a =>
      ⟨⟨t a.hom • x, hfix a⟩, ⟨t a.hom, rfl⟩⟩
    apply Finite.of_injective g
    intro a b hab
    apply Functor.Elements.hom_ext
    have he : t a.hom = t b.hom := congrArg (fun v => v.2.hom) hab
    exact (ht a.hom).symm.trans ((congrArg π he).trans (ht b.hom))

private lemma sum_vanish {A : Type u} [Group A] [Fintype A] {K : Type w} [Field K]
    (f : A → K) (a : A) (k : K) (hk : k ≠ 1) (he : ∀ x, f (a * x) = k * f x) :
    ∑ x, f x = 0 := by
  have h : k * (∑ x, f x) = ∑ x, f x := by
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun x _ => (he x).symm).trans (Equiv.sum_comp (Equiv.mulLeft a) f)
  by_contra hne
  exact hk (mul_right_cancel₀ hne (h.trans (one_mul _).symm))

variable {P : Type u} [CommGroup P] {Q : Type v} [CommGroup Q] {M : Type i}
  [MulAction P M] [MulAction Q M] {s : P ≃* P} {t : Q ≃* Q} {τ : M ≃ M}
  {hs : ∀ p m, τ (p • m) = s p • τ m} {ht : ∀ q m, τ (q • m) = t q • τ m}

private lemma liftTwists (π : P →* Q) (hπ : Function.Surjective π)
    (he : ∀ p, π (s p) = t (π p)) (ha : ∀ (p : P) (m : M), p • m = π p • m) :
    ∃ f : TwistedPoint s τ hs → TwistedPoint t τ ht,
      (∀ p x, f (p • x) = π p • f x) ∧ (∀ x, (f x).twist = π x.twist) ∧
      ∀ y, ∃ e : π.ker ≃ {x // f x = y}, ∀ (k a : π.ker),
        (e (k * a)).val.twist = k.val * (e a).val.twist := by
  let f : TwistedPoint s τ hs → TwistedPoint t τ ht := fun x =>
    ⟨x.point, π x.twist, by rw [← ha, x.fixed]⟩
  refine ⟨f, ?_, fun _ => rfl, ?_⟩
  · intro p x
    apply TwistedPoint.ext (ha p x.point)
    change π (p * x.twist * (s p)⁻¹) = π p * π x.twist * (t (π p))⁻¹
    rw [map_mul, map_mul, map_inv, he]
  intro y
  obtain ⟨p, hp⟩ := hπ y.twist
  have hk (k : π.ker) : π (k.val * p) = y.twist := by
    rw [map_mul, MonoidHom.mem_ker.mp k.property, one_mul, hp]
  let g : π.ker → {x // f x = y} := fun k =>
    ⟨⟨y.point, k.val * p, by rw [ha, hk, y.fixed]⟩, TwistedPoint.ext rfl (hk k)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      have h : a.val * p = b.val * p := congrArg (fun z => z.val.twist) hab
      exact Subtype.ext (mul_right_cancel h)
    · rintro ⟨x, hx⟩
      have hxp : π x.twist = y.twist := congrArg TwistedPoint.twist hx
      refine ⟨⟨x.twist * p⁻¹, ?_⟩, Subtype.ext (TwistedPoint.ext ?_ ?_)⟩
      · rw [MonoidHom.mem_ker, map_mul, map_inv, hxp, hp, mul_inv_cancel]
      · exact (congrArg TwistedPoint.point hx).symm
      · exact inv_mul_cancel_right _ _
  exact ⟨Equiv.ofBijective g hg, fun k a => mul_assoc k.val a.val p⟩

set_option maxHeartbeats 800000 in
/-- Each lift contributes the same weight for a descending character. Otherwise
translation by a kernel element forces the sum over the fibre to vanish. -/
theorem finiteKernelMass : FiniteKernelMassStatement.{u, v, i, w} := by
  classical
  intro P _ Q _ π hπ _ s t he M _ _ τ hs ht ha h cl hcl
  obtain ⟨ρ, hρ, hr, _, hfactor⟩ := twistQuotient.{u, v, w} P Q π hπ s t he
  obtain ⟨f, hf, htw, hlift⟩ := liftTwists (hs := hs) (ht := ht) π hπ he ha
  choose e he' using hlift
  let A := ActionCategory.objEquiv P (TwistedPoint s τ hs)
  let B := ActionCategory.objEquiv Q (TwistedPoint t τ ht)
  let _ := Fintype.ofFinite π.ker
  let _ : ∀ y, Fintype {x // f x = y} := fun y => Fintype.ofEquiv π.ker (e y)
  let g := fun y => (e y 1).val
  have hg (y) : f (g y) = y := (e y 1).property
  have h' := finiteImage π hπ f (fun y => ⟨g y, hg y⟩) hf h
  have hval (x) : (ρ (cl.val (A x))).val = twistClass t (f x).twist := by
    rw [htw]
    exact hr _ x.twist (hcl _)
  -- The projected class is determined by the twist downstairs, independently of the lift.
  let c := fun y : TwistedGroupoid t τ ht => ρ (cl.val (A (g y.back)))
  have hc (y) : (c y).val = twistClass t y.back.twist := by
    unfold c
    rw [hval, hg]
  have hpush (x) : ρ (cl.val (A x)) = c (B (f x)) :=
    Subtype.ext ((hval x).trans (hc (B (f x))).symm)
  let cl' : Weight (TwistedGroupoid t τ ht) (CommGroup.torsion (TwistCoinvariants t)) := {
    val := c
    invariant := by
      intro x y a
      obtain ⟨p, hp⟩ := hπ a.hom
      have hx : f (p • g x.back) = y.back := by
        rw [hf, hp, hg]
        exact a.map_val
      have ha' : cl.val (A (g x.back)) = cl.val (A (p • g x.back)) := cl.invariant ⟨p, rfl⟩
      exact (congrArg ρ ha').trans (Subtype.ext ((hval _).trans (by rw [hx, hc]))) }
  refine ⟨h', cl', ρ, hc, hρ, hr, ?_⟩
  intro K _ _
  obtain ⟨_, hsum⟩ := actionFiber.{u, v, max u i, max v i, w} P Q π hπ _ _ f hf h'
  constructor
  · intro χ
    apply hsum K
    intro y
    rw [← Equiv.sum_comp (e y)]
    calc
      _ = ∑ _k : π.ker, (classWeight cl' χ).val (B y) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        change (χ (ρ (cl.val (A (e y k).val))) : K) = (χ (c (B y)) : K)
        rw [hpush, (e y k).property]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  · intro κ hκ
    -- Choose a kernel translation with nontrivial character value.
    have hw := mt (hfactor Kˣ κ).mpr hκ
    push Not at hw
    obtain ⟨k, a, ha', hne⟩ := hw
    let zero : Weight (TwistedGroupoid t τ ht) K := ⟨fun _ => 0, fun _ => rfl⟩
    have hz : weightedCard h' zero = 0 := by
      unfold weightedCard
      exact Finset.sum_eq_zero fun _ _ => zero_div _
    rw [← hz]
    apply hsum K
    intro y
    change _ = _ * (0 : K)
    rw [mul_zero, ← Equiv.sum_comp (e y)]
    refine sum_vanish _ k (κ a : K) (fun h => hne (Units.ext h)) ?_
    intro d
    have hd : cl.val (A (e y (k * d)).val) = a * cl.val (A (e y d).val) := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, hcl, hcl, ha']
      change twistClass s (e y (k * d)).val.twist = _
      rw [he', map_mul]
      rfl
    change (κ (cl.val (A (e y (k * d)).val)) : K) = _
    rw [hd, map_mul, Units.val_mul]
    rfl

end Langlands.Ngo.Counting
