import Langlands.GroupScheme.HenselianComponentsProof
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints
import Langlands.Ngo.Hitchin.NeutralModel
import Langlands.Ngo.Hitchin.NormLifting
import Langlands.Ngo.Hitchin.NeutralDivision
import Langlands.Ngo.Local.TameLeadingProof
import Langlands.Ngo.Local.CyclicLeadingTermProof

/-! # Division of sections with neutral reduction -/

noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.Obj CategoryTheory.MonObj HenselianComponents

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {R k : Type u} [CommRing R] [HenselianLocalRing R] [Field k] [IsAlgClosed k]
  [Algebra R k]

private theorem liftSection (hk : Function.Surjective (algebraMap R k))
    {G : GroupScheme (Spec (.of R))} (f : G ⟶ G)
    [Smooth f.hom.hom.left] [Surjective f.hom.hom.left] (x : rationalPoints G) :
    ∃ y : rationalPoints G, y ≫ f.hom.hom = x := by
  let p := pullback.snd f.hom.hom.left x.left
  obtain ⟨b, hb⟩ := Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.exists_lift_of_surjective
    p (Spec.algebraMap R k)
  obtain ⟨a, ha, -⟩ :=
    Langlands.CommutativeAlgebra.HenselianSections.exists_section_of_smooth_of_surjective hk p b hb
  let y := a ≫ pullback.fst f.hom.hom.left x.left
  have hy : y ≫ f.hom.hom.left = x.left := by
    unfold y
    rw [Category.assoc, pullback.condition, ← Category.assoc, ha, Category.id_comp]
  have hw : y ≫ G.X.hom = 𝟙 _ := by
    calc
      _ = y ≫ f.hom.hom.left ≫ G.X.hom := by rw [Over.w]
      _ = _ := by rw [← Category.assoc, hy]; exact Over.w x
  exact ⟨Over.homMk y hw, Over.OverMorphism.ext hy⟩

/-- Every section reducing to the identity component has an `n`th root with the same
reduction property when `n` is invertible in the base ring. -/
theorem exists_root_of_reduction_one (hk : Function.Surjective (algebraMap R k))
    (H : CommGroupScheme (Spec (.of R))) [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (x : rationalPoints H.toGrp) (hx : reductionComponent k H.toGrp x = 1)
    (n : ℕ) (hn : IsUnit (n : R)) :
    ∃ y : rationalPoints H.toGrp, reductionComponent k H.toGrp y = 1 ∧ y ^ n = x := by
  let B := NeutralModel.ofSmooth H
  have hker := reductionComponent_ker hk B.neutral
  have hx' : x ∈ (reductionComponent k H.toGrp).ker := hx
  rw [hker] at hx'
  obtain ⟨x₀, hx₀⟩ := hx'
  have hn' : IsUnit (n : Γ(Spec (.of R), ⊤)) := by
    simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom
  -- Restrict multiplication to the neutral open, then factor it back through that open.
  let q := B.inclusion ≫ (n • 𝟙 H)
  have hq : Smooth (CommGroupScheme.groupHom q).hom.hom.left := by
    have : Smooth (CommGroupScheme.groupHom (n • 𝟙 H)).hom.hom.left :=
      NormLifting.smooth_of_nsmul _ (𝟙 H) hn' (Category.id_comp _)
    change Smooth ((CommGroupScheme.groupHom B.inclusion).hom.hom.left ≫
      (CommGroupScheme.groupHom (n • 𝟙 H)).hom.hom.left)
    infer_instance
  have := B.factor_smooth q hq
  have := B.factor_surjective q hq
  obtain ⟨y₀, hy₀⟩ := liftSection hk (CommGroupScheme.groupHom (B.factor q)) x₀
  refine ⟨rationalPoints.map (CommGroupScheme.groupHom B.inclusion) y₀, ?_, ?_⟩
  · rw [← MonoidHom.mem_ker, hker]
    exact ⟨y₀, rfl⟩
  · have h := congrArg (fun g => y₀ ≫ (CommGroupScheme.groupHom g).hom.hom)
      (B.factor_inclusion q)
    change y₀ ≫ (CommGroupScheme.groupHom (B.factor q)).hom.hom ≫
        (CommGroupScheme.groupHom B.inclusion).hom.hom =
      y₀ ≫ (CommGroupScheme.groupHom B.inclusion).hom.hom ≫
        (CommGroupScheme.groupHom (n • 𝟙 H)).hom.hom at h
    rw [← Category.assoc, hy₀, ← Category.assoc, NormLifting.comp_nsmul_id] at h
    exact h.symm.trans hx₀

open Multiplicative Langlands.LocalField.TameLaurent Local

private theorem large_unit (K : Type u) [Field K] (a : ℕ) :
    ∃ m : ℕ, a < m ∧ (m : K) ≠ 0 := by
  by_cases h : ((a + 1 : ℕ) : K) = 0
  · refine ⟨a + 1 + 1, by omega, ?_⟩
    rw [Nat.cast_add_one, h, zero_add]
    exact one_ne_zero
  exact ⟨a + 1, Nat.lt_succ_self a, h⟩

omit [IsAlgClosed k] in
private theorem unit_lift (hk : Function.Surjective (algebraMap R k))
    {m : ℕ} (hm : (m : k) ≠ 0) : IsUnit (m : R) := by
  have : IsLocalHom (algebraMap R k) := IsLocalHom.of_surjective _ hk
  rw [← isUnit_map_iff (algebraMap R k), map_natCast]
  exact isUnit_iff_ne_zero.mpr hm

private theorem order_trivial (hk : Function.Surjective (algebraMap R k))
    (H : CommGroupScheme (Spec (.of R))) [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (f : rationalPoints H.toGrp →* Multiplicative ℤ) (x : rationalPoints H.toGrp)
    (hx : reductionComponent k H.toGrp x = 1) : f x = 1 := by
  apply toAdd.injective
  change (f x).toAdd = 0
  by_contra h
  obtain ⟨m, hm, hu⟩ := large_unit k (f x).toAdd.natAbs
  obtain ⟨y, -, hy⟩ := exists_root_of_reduction_one hk H x hx m (unit_lift hk hu)
  have hd : (m : ℤ) ∣ (f x).toAdd := by
    rw [← hy, map_pow, toAdd_pow, nsmul_eq_mul]
    exact dvd_mul_right _ _
  have hd' : m ∣ (f x).toAdd.natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  exact hm.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h) hd')

variable {M : Type w} [AddCommGroup M] {s : Module.End ℤ M}

omit [IsAlgClosed k] in
private theorem invariant_sum (p : Multiplicative M →* kˣ)
    (hp : ∀ x, p (ofAdd (s x)) = p (ofAdd x)) (z : M) (n : ℕ) :
    p (ofAdd (cyclicSum s n z)) = p (ofAdd z) ^ n := by
  have h (j : ℕ) : p (ofAdd ((s ^ j) z)) = p (ofAdd z) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Module.End.mul_apply, hp, ih]
  unfold cyclicSum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, LinearMap.add_apply, ofAdd_add, map_mul, ih, h, pow_succ]

/-- Neutral reduction gives divisibility by unit integers and tame neutrality under
every equivariant evaluation. -/
theorem neutralDivision : NeutralDivisionStatement.{u,v,w} := by
  intro R k _ _ _ _ _ hk H _ _ x hx
  refine ⟨exists_root_of_reduction_one hk H x hx, ?_⟩
  intro F _ _ _ _ _ c ζ σ M _ _ s n hn hs hσ ev he
  have ho (x : rationalPoints H.toGrp) (hx : reductionComponent k H.toGrp x = 1)
      (z : M) : tameOrder c (ev x (ofAdd z)) = 1 := by
    exact order_trivial hk H ((tameOrder c).comp ((MonoidHom.eval (ofAdd z)).comp ev)) x hx
  obtain ⟨y, hy, hpow⟩ := exists_root_of_reduction_one hk H x hx n (unit_lift hk hn)
  -- The leading character of the root is invariant because its rotation exponent is zero.
  let p := (tameLeading c).comp (ev y)
  have hp (z : M) : p (ofAdd (s z)) = p (ofAdd z) := by
    change tameLeading c (ev y (ofAdd (s z))) = tameLeading c (ev y (ofAdd z))
    rw [he y z, (tame_rotation hσ _).2, ho y hy z, toAdd_one, zpow_zero, one_mul]
  have : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  intro z
  obtain ⟨a, ha⟩ := (tameOrder_one_iff c _).mp (ho x hx z)
  refine ⟨a, ha, fun hz => ?_⟩
  have hsum := invariant_sum p hp z n
  rw [(cyclicSum_zero_iff hs z).mpr hz, ofAdd_zero, map_one] at hsum
  rw [← (tame_integral_spec c a).2, ha, ← hpow, map_pow, MonoidHom.pow_apply, map_pow]
  exact hsum.symm

end Langlands.Ngo.Hitchin
