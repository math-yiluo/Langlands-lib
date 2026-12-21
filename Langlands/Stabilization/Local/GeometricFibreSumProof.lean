import Langlands.Stabilization.Local.GeometricFibreSum

/-! # Summation over stable classes and outer orbits -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local
open GroupScheme Endoscopy.SimultaneousTransfer GeometricIndices

universe u v

private theorem sum_free {G : Type*} [Group G] [Finite G] {Y : Type*} [MulAction G Y]
    [Fintype Y] [Fintype (MulAction.orbitRel.Quotient G Y)]
    (h : ∀ (u : G) (z : Y), u • z = z → u = 1)
    (f : MulAction.orbitRel.Quotient G Y → ℂ) :
    (∑ z : Y, f (Quotient.mk _ z)) =
      ∑ q : MulAction.orbitRel.Quotient G Y, (Nat.card G : ℂ) * f q := by
  let Ω := MulAction.orbitRel.Quotient G Y
  let π : Y → Ω := Quotient.mk _
  let e : Ω × G → Y := fun p => p.2 • p.1.out
  have proj (q : Ω) (g : G) : π (e (q, g)) = q :=
    (show π (e (q, g)) = π q.out from Quotient.sound ⟨g, rfl⟩).trans (Quotient.out_eq q)
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨q, a⟩ ⟨r, b⟩ hab
      have eq : q = r := (proj q a).symm.trans ((congrArg π hab).trans (proj r b))
      subst r
      have hi : b⁻¹ * a = 1 := h _ q.out (by
        rw [mul_smul, show a • q.out = b • q.out from hab, inv_smul_smul])
      exact Prod.ext rfl (inv_mul_eq_one.mp hi).symm
    · intro z
      have hz : π z = π (π z).out := (Quotient.out_eq (π z)).symm
      obtain ⟨a, ha⟩ := Quotient.exact hz
      exact ⟨(π z, a), ha⟩
  let := Fintype.ofFinite G
  change (∑ z : Y, f (π z)) = _
  rw [← Equiv.sum_comp (Equiv.ofBijective e he) (fun z => f (π z)), Fintype.sum_prod_type]
  simp [Equiv.ofBijective_apply, proj, Nat.card_eq_fintype_card]
  rfl

private def refocus {F : Type u} [Field F] {M : GroupScheme (Spec (CommRingCat.of F))}
    {θ : M ≅ M} {g : Regular θ} (T : StableRepresentatives θ g) (y : ↥T.reps) :
    StableRepresentatives θ y.val where
  reps := T.reps
  stable p hp := (T.stable _ y.property).symm.trans (T.stable p hp)
  covers q hq := T.covers q ((T.stable _ y.property).trans hq)
  unique := T.unique

private theorem cancel_component {o r v' c n : ℝ} (t q : ℝ) (ho : o ≠ 0) (hr : r ≠ 0)
    (hv : v' ≠ 0) (hc : c ≠ 0) (hn : n ≠ 0) :
    o * ((o⁻¹ * r * v'⁻¹ * t⁻¹ * n⁻¹ * (c * q)) * r⁻¹ * v') =
      n * (q / c * t⁻¹ * (c / n) ^ 2) := by
  field_simp

attribute [local instance] GeometricIndices.pointTopology GeometricIndices.pointMeasurable
  GeometricIndices.pointBorel GeometricIndices.pointGroup
attribute [local instance high] Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Endoscopy.TwistedSpace.quotientBorelSpace

/-- Count the outer orbits and pass to rational classes over one stable source class. -/
theorem geometricFibreSum : GeometricFibreSumStatement.{u,v} := by
  intro F _ _ _ _ M _ _ _ θ W _ _ L b A g T _ _ _ _ hfree
  refine ⟨fun y => finiteX (refocus T y), ?_⟩
  intro a m d S t r v' ht hr hv hcoef f term weight
  constructor
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun D _ =>
      sum_free (((A.charts D).free_iff g).mp (hfree D)) (fun o => term ⟨D, o⟩)
  · have hn : 0 < T.reps.card := by
      rw [← k_eq_card T, k]
      have := finiteX T
      exact Nat.card_pos
    have each (e : XE A g) (y : ↥T.reps) :
        (Nat.card e.1.val.val.Out : ℂ) * term e = (T.reps.card : ℂ) * (weight y * f e) := by
      have hvol : fullVolume (d y) =
          (centralizerCount (m y) : ℝ) * (d y).quotient.ν.real Set.univ := by
        let := Fintype.ofFinite (IdentityComponent.RationalComponentQuotient (m y).Z)
        rw [centralizerCount_eq, Nat.card_eq_fintype_card]
        simp [fullVolume]
      have ho : 0 < Nat.card e.1.val.val.Out := Nat.card_pos
      have h : (Nat.card e.1.val.val.Out : ℝ) *
          (endoscopicCoefficient S e.1.val * (r e : ℝ)⁻¹ * v' e) = (T.reps.card : ℝ) * weight y := by
        have hk : k y.val = T.reps.card := k_eq_card (refocus T y)
        dsimp only [weight, x, iPrime]
        rw [hcoef e y, hvol, ht, hk]
        exact cancel_component _ _ (Nat.cast_ne_zero.mpr ho.ne') (Nat.cast_ne_zero.mpr (hr e).ne')
          (hv e).ne' (Nat.cast_ne_zero.mpr (centralizerCount_pos (m y)).ne') (Nat.cast_ne_zero.mpr hn.ne')
      dsimp only [term]
      rw [← mul_assoc, ← mul_assoc]
      exact congrArg (· * f e) (by exact_mod_cast h)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset ↥T.reps))]
    refine Finset.sum_congr rfl fun e _ => ?_
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℂ) |>.mpr hn.ne')
    rw [Finset.mul_sum]
    simp only [← each, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

end Langlands.Stabilization.Local
