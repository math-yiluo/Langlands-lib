import Langlands.Ngo.Endoscopy.WeylInclusion
import Langlands.Ngo.ToralTransferProof
import Langlands.Ngo.Local.CameralArcProof
import Langlands.Ngo.Local.LieDefect

/-! # Resultant order and conductor under split endoscopic transfer -/

noncomputable section

universe u v w z

namespace Langlands.Ngo.Local

variable {K : Type u} [Field K] {I : Type v} {J : Type w} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {G : RootDatum I X Y} {H : RootDatum J X Y}
  (h : IsRootSubdatum G H) (i : toralInvariants K G ≤ toralInvariants K H)
  (a : toralInvariants K H →ₐ[K] PowerSeries K)

/-- The ambient parameter is the composite with the inclusion of invariants. -/
def transferArc : toralInvariants K G →ₐ[K] PowerSeries K :=
  a.comp (Subalgebra.inclusion i)

theorem IsCameralLift.transfer {x : toralAlgebra K X →ₐ[K] GeometricClosure K}
    (hx : IsCameralLift a x) : IsCameralLift (transferArc i a) x :=
  fun r => hx (Subalgebra.inclusion i r)

include h in
theorem cameralMonodromy_transfer (x : toralAlgebra K X →ₐ[K] GeometricClosure K)
    (hg : HasFreeOrbit (LaurentSeries K) (toralAction K G) x)
    (hh : HasFreeOrbit (LaurentSeries K) (toralAction K H) x) (σ : Inertia K) :
    cameralMonodromy G x hg σ = weylInclusion h (cameralMonodromy H x hh σ) := by
  refine (hg σ).unique (monodromy_spec _ _ _ hg σ) ?_
  intro t
  have hw (w : H.weylGroup) : toralAction K G (weylInclusion h w) = toralAction K H w := by
    change toralMap K (weylInclusion h w).val.weightEquiv.toLinearMap =
      toralMap K w.val.weightEquiv.toLinearMap
    rw [weylInclusion_weight]
  rw [hw]
  exact monodromy_spec _ _ _ hh σ t

include h in
theorem cameralConductor_transfer (x : toralAlgebra K X →ₐ[K] GeometricClosure K)
    (hg : HasFreeOrbit (LaurentSeries K) (toralAction K G) x)
    (hh : HasFreeOrbit (LaurentSeries K) (toralAction K H) x) :
    cameralConductor G x hg = cameralConductor H x hh := by
  have hw (w : H.weylGroup) : lieAction K G (weylInclusion h w) = lieAction K H w := by
    change ((characterAction G (weylInclusion h w)⁻¹).baseChange ℤ K X X).dualMap =
      ((characterAction H w⁻¹).baseChange ℤ K X X).dualMap
    rw [← map_inv, show characterAction G (weylInclusion h w⁻¹) = characterAction H w⁻¹ from
      weylInclusion_weight h w⁻¹]
  have hfix : fixedSpace (lieAction K G) (cameralMonodromy G x hg).range =
      fixedSpace (lieAction K H) (cameralMonodromy H x hh).range := by
    ext v
    constructor
    · intro hv w hw'
      obtain ⟨σ, rfl⟩ := hw'
      rw [← hw, ← cameralMonodromy_transfer h x hg hh σ]
      exact hv _ ⟨σ, rfl⟩
    · intro hv w hw'
      obtain ⟨σ, rfl⟩ := hw'
      rw [cameralMonodromy_transfer h x hg hh σ, hw]
      exact hv _ ⟨σ, rfl⟩
  unfold cameralConductor conductor
  rw [hfix]

variable [Finite I] [Finite J] [Module.Free ℤ X] [Module.Finite ℤ X]
  [G.IsReduced] [Finite G.weylGroup]
  {S : Finset X} (hs : IsComplementaryHalf G H S)

include h hs in
private theorem exists_resultant (K : Type u) [Field K]
    (i : toralInvariants K G ≤ toralInvariants K H) :
    ∃ r : toralInvariants K H, r.val = toralResultantProduct K S ∧
      Subalgebra.inclusion i (rootDiscriminant K G) =
        rootDiscriminant K H * (-1) ^ S.card * r ^ 2 := by
  obtain ⟨_, _, _, _, hr⟩ := toralTransferFinite K X Y I J G H h
  exact hr S hs

/-- An equation of the endoscopic resultant divisor on the split base. -/
def endoscopicResultant : toralInvariants K H :=
  (exists_resultant h hs K i).choose

theorem endoscopicResultant_val :
    (endoscopicResultant h i hs).val = toralResultantProduct K S :=
  (exists_resultant h hs K i).choose_spec.1

/-- The local degree of the resultant on an arc with regular ambient generic point. -/
def resultantOrder : ℕ := (a (endoscopicResultant h i hs)).order.toNat

theorem transferArc_factorization :
    transferArc i a (rootDiscriminant K G) =
      a (rootDiscriminant K H) * (-1) ^ S.card * a (endoscopicResultant h i hs) ^ 2 := by
  change a (Subalgebra.inclusion i (rootDiscriminant K G)) = _
  rw [(exists_resultant h hs K i).choose_spec.2, map_mul, map_mul, map_pow,
    map_neg, map_one, map_pow]
  rfl

theorem transferArc_nonzero (ha : transferArc i a (rootDiscriminant K G) ≠ 0) :
    a (rootDiscriminant K H) ≠ 0 ∧ a (endoscopicResultant h i hs) ≠ 0 := by
  rw [transferArc_factorization h i a hs] at ha
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul ha),
    fun e => ha (by rw [e, zero_pow (by decide : 2 ≠ 0), mul_zero])⟩

theorem discriminantOrder_transfer (ha : transferArc i a (rootDiscriminant K G) ≠ 0) :
    discriminantOrder (transferArc i a) = discriminantOrder a + 2 * resultantOrder h i a hs := by
  obtain ⟨hd, hr⟩ := transferArc_nonzero h i a hs ha
  have hd' := PowerSeries.order_eq_top.not.mpr hd
  have hr' := PowerSeries.order_eq_top.not.mpr hr
  unfold discriminantOrder resultantOrder
  rw [transferArc_factorization h i a hs, PowerSeries.order_mul, PowerSeries.order_mul,
    PowerSeries.order_pow, PowerSeries.order_neg, PowerSeries.order_one, smul_zero, add_zero,
    pow_two, PowerSeries.order_mul, ENat.toNat_add hd' (by simp [hr']),
    ENat.toNat_add hr' hr', two_mul]

theorem resultantOrder_independent {T : Finset X} (ht : IsComplementaryHalf G H T)
    (ha : transferArc i a (rootDiscriminant K G) ≠ 0) :
    resultantOrder h i a hs = resultantOrder h i a ht := by
  have h₁ := discriminantOrder_transfer h i a hs ha
  have h₂ := discriminantOrder_transfer h i a ht ha
  omega

variable [IsAlgClosed K] [Module.Free ℤ Y] [Module.Finite ℤ Y] [H.IsReduced]
  {b : G.Base} {c : H.Base}

include h hs in
theorem exists_common_cameral_lift (hb : GoodCharacteristic K b) (hc : GoodCharacteristic K c)
    (ha : transferArc i a (rootDiscriminant K G) ≠ 0) :
    ∃ x : toralAlgebra K X →ₐ[K] GeometricClosure K,
      IsCameralLift a x ∧ IsCameralLift (transferArc i a) x ∧
      HasFreeOrbit (LaurentSeries K) (toralAction K G) x ∧
      HasFreeOrbit (LaurentSeries K) (toralAction K H) x := by
  have hG := cameralMonodromyOfRegularArc K I X Y G b hb (transferArc i a) ha
  have hH := cameralMonodromyOfRegularArc K J X Y H c hc a (transferArc_nonzero h i a hs ha).1
  obtain ⟨x, hx⟩ := hH.1
  have hy := hx.transfer i a
  exact ⟨x, hx, hy, (hG.2 x hy).choose, (hH.2 x hx).choose⟩

/-- The difference of the two invariant normalization defects is the resultant order. -/
theorem lieDefectDimension_transfer
    [Module.Finite (PowerSeries K) (cameralAlgebra (transferArc i a))]
    [Module.Finite (PowerSeries K) (cameralAlgebra a)]
    (dG : LieDefectIndexStatement.{u,v,z}) (dH : LieDefectIndexStatement.{u,w,z})
    (hb : GoodCharacteristic K b) (hc : GoodCharacteristic K c)
    (ha : transferArc i a (rootDiscriminant K G) ≠ 0) :
    lieDefectDimension (transferArc i a) = lieDefectDimension a + resultantOrder h i a hs := by
  obtain ⟨x, hx, hy, hg, hh⟩ := exists_common_cameral_lift h i a hs hb hc ha
  obtain ⟨_, _, hG⟩ := dG K I X Y G b hb (transferArc i a) ha
  obtain ⟨_, _, hH⟩ := dH K J X Y H c hc a (transferArc_nonzero h i a hs ha).1
  have eg := hG x hy hg
  have eh := hH x hx hh
  rw [cameralConductor_transfer h x hg hh, discriminantOrder_transfer h i a hs ha] at eg
  omega

end Langlands.Ngo.Local
