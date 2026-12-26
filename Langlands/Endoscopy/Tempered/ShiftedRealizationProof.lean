import Langlands.Endoscopy.Tempered.ShiftedRealizationStatement
import Langlands.Endoscopy.GenericIntertwining.LeftCocycleFromFactorsProof

/-! # Moving a residual involution into the Weyl lift

For a lift `y` of a Weyl element represented by `m * x.rep`, with `m` in the Levi, the
pullback parabolic of `y` is the pullback parabolic of `x`, so normalized operators for the
same family and scalar differ by left translation by `m⁻¹`. When `m ^ 2 = 1`, the positive
half modulus is trivial at `m⁻¹`, and composing an extension for `x` with `τ m` gives an
extension for `y` whose paired self-map is the original one. In a generic realization this
is `ShiftedRealizationStatement`. -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open GenericIntertwining Aubert.General

universe u v w i g r o a

section Comparison
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {D : Parabolic G} {V : Type r} [AddCommGroup V] [Module ℂ V]
  {x y : Lift D D} {m : D.M}

omit [LocallyCompactSpace G] in
/-- Two lifts whose representatives differ by a Levi element on the left have the same
pullback Levi parabolic: conjugation by the Levi element preserves `D.P` and `D.N`. -/
private theorem samePullback (h : y.rep = (m : G) * x.rep) : y.pullback = x.pullback := by
  have step (H : Subgroup G) (hn : (m : G) ∈ Subgroup.normalizer (H : Set G)) (g : G) :
      y.rep * g * y.rep⁻¹ ∈ H ↔ x.rep * g * x.rep⁻¹ ∈ H := by
    rw [Subgroup.mem_normalizer_iff] at hn
    rw [h, hn (x.rep * g * x.rep⁻¹)]
    group
  have hm : (m : G) ∈ D.P := D.split.levi_le m.property
  have hp : y.pullback.P = x.pullback.P := by
    ext g
    rw [y.transports_pullback.parabolic, x.transports_pullback.parabolic]
    exact step D.P (Subgroup.le_normalizer hm) g
  have hn : y.pullback.N = x.pullback.N := by
    ext g
    rw [y.transports_pullback.radical, x.transports_pullback.radical]
    exact step D.N (D.split.le_normalizer hm) g
  suffices ∀ A B : LeviParabolic D.M, A.P = B.P → A.N = B.N → A = B from this _ _ hp hn
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ rfl rfl
  rfl

omit [LocallyCompactSpace G] in
/-- An equivalence `E : x τ → τ` followed by `τ m` is an equivalence `y τ → τ` when
`y.rep = m * x.rep`. -/
private def newExtension (h : y.rep = (m : G) * x.rep) (τ : Representation ℂ D.M V)
    (E : (x.act τ).Equiv τ) : (y.act τ).Equiv τ := by
  let t : V ≃ₗ[ℂ] V :=
    { toLinearMap := τ m
      invFun := τ m⁻¹
      left_inv := fun v => by
        change τ m⁻¹ (τ m v) = v
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      right_inv := fun v => by
        change τ m (τ m⁻¹ v) = v
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] }
  refine Representation.Equiv.mk (E.toLinearEquiv.trans t) (fun n => ?_)
  have hn : y.levi.symm n = x.levi.symm (m⁻¹ * n * m) := by
    apply Subtype.ext
    change y.rep⁻¹ * (n : G) * y.rep = x.rep⁻¹ * ((m⁻¹ * n * m : D.M) : G) * x.rep
    rw [h, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  ext v
  change τ m (E.toIntertwiningMap (τ (y.levi.symm n) v)) = τ n (τ m (E.toIntertwiningMap v))
  rw [hn]
  change τ m (E.toIntertwiningMap (x.act τ (m⁻¹ * n * m) v)) = _
  rw [E.toIntertwiningMap.isIntertwining, ← Module.End.mul_apply, ← map_mul,
    ← Module.End.mul_apply, ← map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The normalized operator for `y` is the normalized operator for `x` translated on the
left by `m⁻¹`. -/
private theorem normalizedTranslate (h : y.rep = (m : G) * x.rep)
    (τ : Representation ℂ D.M V) (F : SameLeviFamily D.M τ) (κ : ℂ) (f) (g : G) :
    D.eval (y.act τ) (y.normalizedOperator τ F κ f) g =
    D.eval (x.act τ) (x.normalizedOperator τ F κ f) ((m : G)⁻¹ * g) := by
  change κ • y.pullback.toParabolic.eval τ (F D.toLevi y.pullback f) (y.rep⁻¹ * g) =
    κ • x.pullback.toParabolic.eval τ (F D.toLevi x.pullback f) (x.rep⁻¹ * ((m : G)⁻¹ * g))
  rw [samePullback h, h, mul_inv_rev, mul_assoc]

/-- For `m ^ 2 = 1`, the self-map paired with `τ m ∘ E` takes the same values as `E`
applied to the normalized operator for `x`. -/
private theorem shiftedValue (h : y.rep = (m : G) * x.rep) (hm : m ^ 2 = 1)
    (τ : Representation ℂ D.M V) (E : (x.act τ).Equiv τ) (F : SameLeviFamily D.M τ)
    (κ : ℂ) (f) (g : G) :
    D.eval τ (y.selfMap τ (y.normalizedOperator τ F κ) (newExtension h τ E) f) g =
      E (D.eval (x.act τ) (x.normalizedOperator τ F κ f) g) := by
  rw [Lift.selfMap_eval, normalizedTranslate h]
  have hi : m⁻¹ ^ 2 = 1 := by rw [inv_pow, hm, inv_one]
  rw [← Subgroup.coe_inv, D.eval_torsion _ (by decide : (2 : ℕ) ≠ 0) hi]
  change τ m (E.toIntertwiningMap (x.act τ m⁻¹ _)) = E.toIntertwiningMap _
  rw [E.toIntertwiningMap.isIntertwining, ← Module.End.mul_apply, ← map_mul,
    mul_inv_cancel, map_one, Module.End.one_apply]

end Comparison

/-- Proof of `ShiftedRealizationStatement`. -/
theorem shiftedRealization : ShiftedRealizationStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D R x p z ε₀ he c _ Z u hu π τ T
  let E := (R.op p z c).extension
  let e : ((Z.lift z.toWeyl).act τ).Equiv τ :=
    Representation.Equiv.mk E.toLinearEquiv (fun n => by
      have ht := Z.act_levi z.toWeyl (Z.model.rep_levi π) (Z.model.levi.symm n)
      rw [MulEquiv.apply_symm_apply] at ht
      change _ ∘ₗ (Z.lift z.toWeyl).act (Z.model.rep π) n = _
      rw [ht]
      exact E.isIntertwining' (Z.model.levi.symm n))
  have hm : (Z.model.levi (1, ε₀)) ^ 2 = 1 := by
    rw [← map_pow, Prod.pow_mk, one_pow, he]
    exact map_one Z.model.levi
  refine ⟨newExtension hu τ e, ?_, fun f => Z.model.sections_ext fun g => ?_⟩
  · change (Z.model.rep π (Z.model.levi (1, ε₀))).comp E.toLinearMap = _
    rw [Z.model.rep_levi]
    rfl
  · exact (shiftedValue hu hm τ e (Z.family τ) (Z.scalar z.toWeyl) (T f) g).trans
      (congrArg E.toLinearEquiv (Z.normalized_eq z.toWeyl f g).symm)

end Langlands.Endoscopy.Tempered
