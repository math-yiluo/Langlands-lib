import Langlands.Representation.Archimedean.ContinuousCoinducedCompactPicture
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Exponential twists in the compact picture

An additive parameter on the inducing subgroup that vanishes on the compact
intersection defines a scalar exponential twist. The restrictions to the compact
subgroup have one common model, with the parameter dependence of the translated
functions given by a continuous coordinate on the full group.
-/

namespace Langlands.Archimedean

open ContRepresentation
open scoped BigOperators

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P K : Subgroup G} {d : ℕ}

/-- The exponential of the evaluation of a complex parameter on a real logarithmic coordinate. -/
noncomputable def coinductionTwistFactor (z : Fin d → ℂ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (∑ i, z i * (x i : ℂ))

@[simp]
theorem coinductionTwistFactor_zero (z : Fin d → ℂ) : coinductionTwistFactor z 0 = 1 := by
  simp [coinductionTwistFactor]

@[simp]
theorem coinductionTwistFactor_zero_parameter (x : Fin d → ℝ) :
    coinductionTwistFactor 0 x = 1 := by
  simp [coinductionTwistFactor]

theorem coinductionTwistFactor_add (z : Fin d → ℂ) (x y : Fin d → ℝ) :
    coinductionTwistFactor z (x + y) = coinductionTwistFactor z x * coinductionTwistFactor z y := by
  simp only [coinductionTwistFactor, Pi.add_apply, Complex.ofReal_add, mul_add,
    Finset.sum_add_distrib, Complex.exp_add]

theorem continuous_coinductionTwistFactor (z : Fin d → ℂ) :
    Continuous (coinductionTwistFactor z) :=
  Complex.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i)))

theorem differentiable_coinductionTwistFactor (x : Fin d → ℝ) :
    Differentiable ℂ (fun z => coinductionTwistFactor z x) := by
  apply Differentiable.cexp
  exact Differentiable.fun_sum fun i _ => (differentiable_apply i).mul_const _

section RelativeParameter

variable (hPK : Function.Surjective fun a : P × K => (a.1 : G) * (a.2 : G))
  (logP : P →ₜ* Multiplicative (Fin d → ℝ))
  (hlog : ∀ m : (P ⊓ K : Subgroup G), logP (Subgroup.inclusion inf_le_left m) = 1)

private noncomputable def coinductionParameterFun (g : G) : Fin d → ℝ :=
  (logP (hPK g).choose.1).toAdd

include hlog in
omit [IsTopologicalGroup G] in
private theorem coinductionParameterFun_mul (p : P) (k : K) :
    coinductionParameterFun hPK logP ((p : G) * (k : G)) = (logP p).toAdd := by
  let a := (hPK ((p : G) * (k : G))).choose
  have ha : (a.1 : G) * (a.2 : G) = (p : G) * (k : G) :=
    (hPK ((p : G) * (k : G))).choose_spec
  have hmid : (p : G)⁻¹ * (a.1 : G) = (k : G) * (a.2 : G)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, inv_mul_eq_iff_eq_mul]
    exact ha
  let m : (P ⊓ K : Subgroup G) :=
    ⟨(p : G)⁻¹ * (a.1 : G), P.mul_mem (P.inv_mem p.property) a.1.property,
      hmid ▸ K.mul_mem k.property (K.inv_mem a.2.property)⟩
  have he : p * Subgroup.inclusion inf_le_left m = a.1 := by
    apply Subtype.ext
    change (p : G) * ((p : G)⁻¹ * (a.1 : G)) = a.1
    simp
  change (logP a.1).toAdd = (logP p).toAdd
  rw [← he, map_mul, hlog m, mul_one]

variable (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))

/-- The real logarithmic induction coordinate is well-defined and continuous on `G = PK`. -/
noncomputable def coinductionRelativeParameter : C(G, Fin d → ℝ) :=
  ⟨coinductionParameterFun hPK logP, by
    have hproper := isProperMap_mul_subgroups hP hK
    apply (hproper.isClosedMap.isQuotientMap hproper.continuous hPK).continuous_iff.mpr
    change Continuous (fun x : P × K => coinductionParameterFun hPK logP ((x.1 : G) * (x.2 : G)))
    simp only [coinductionParameterFun_mul hPK logP hlog]
    exact continuous_toAdd.comp (logP.continuous.comp continuous_fst)⟩

@[simp]
theorem coinductionRelativeParameter_mul (p : P) (k : K) :
    coinductionRelativeParameter hPK logP hlog hP hK ((p : G) * (k : G)) = (logP p).toAdd :=
  coinductionParameterFun_mul hPK logP hlog p k

end RelativeParameter

section InducingAction

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [Module ℂ V] [ContinuousSMul ℂ V] (π : ContRepresentation ℂ P V)
  (logP : P →ₜ* Multiplicative (Fin d → ℝ))

/-- Twist the inducing action by the exponential character at parameter `z`. -/
noncomputable def coinductionExponentialTwist (z : Fin d → ℂ) : ContRepresentation ℂ P V :=
  .ofMonoidHom
    { toFun := fun p => coinductionTwistFactor z (logP p).toAdd • π p
      map_one' := by simp
      map_mul' := by
        intro p q
        rw [map_mul logP, map_mul π]
        change coinductionTwistFactor z ((logP p).toAdd + (logP q).toAdd) • (π p * π q) = _
        rw [coinductionTwistFactor_add]
        ext v
        simp [smul_smul, mul_comm] }

omit [IsTopologicalGroup G] in
@[simp]
theorem coinductionExponentialTwist_apply (z : Fin d → ℂ) (p : P) (v : V) :
    coinductionExponentialTwist π logP z p v = coinductionTwistFactor z (logP p).toAdd • π p v := rfl

omit [IsTopologicalGroup G] in
theorem continuous_coinductionExponentialTwist (hπ : Continuous fun x : P × V => π x.1 x.2)
    (z : Fin d → ℂ) : Continuous fun x : P × V => coinductionExponentialTwist π logP z x.1 x.2 :=
  ((continuous_coinductionTwistFactor z).comp
    (continuous_toAdd.comp (logP.continuous.comp continuous_fst))).smul hπ

end InducingAction

section CompactAction

variable [T2Space G] {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [Module ℂ V] [ContinuousSMul ℂ V] {π : ContRepresentation ℂ P V}
  {σ : ContRepresentation ℂ (P ⊓ K : Subgroup G) V}
  (hσ : ∀ m : (P ⊓ K : Subgroup G), σ m = π (Subgroup.inclusion inf_le_left m))
  (hPK : Function.Surjective fun a : P × K => (a.1 : G) * (a.2 : G))
  (logP : P →ₜ* Multiplicative (Fin d → ℝ))
  (hlog : ∀ m : (P ⊓ K : Subgroup G), logP (Subgroup.inclusion inf_le_left m) = 1)
  (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
  (hπ : Continuous fun x : P × V => π x.1 x.2)

/-- Each twisted coinduction restricts to the same continuous `K`-module. -/
noncomputable def coinducedExponentialTwistCompactEquiv (z : Fin d → ℂ) :
    (((coinductionExponentialTwist π logP z).coind (subgroupSubtypeHom P)).restrict K.subtype).Equiv
      (σ.coind (subgroupInclusionHom inf_le_right)) :=
  coindRestrictCompactEquiv (fun m => by
    rw [hσ m]
    change π (Subgroup.inclusion inf_le_left m) =
      coinductionTwistFactor z (logP (Subgroup.inclusion inf_le_left m)).toAdd •
        π (Subgroup.inclusion inf_le_left m)
    simp [hlog m]) hPK hP hK (continuous_coinductionExponentialTwist π logP hπ z)

/-- The translated action of `G` on the common compact space at each exponential parameter. -/
noncomputable def coinducedExponentialTwistCompact (z : Fin d → ℂ) :
    ContRepresentation ℂ G (σ.coindV (subgroupInclusionHom inf_le_right)) :=
  let e := (coinducedExponentialTwistCompactEquiv hσ hPK logP hlog hP hK hπ z).toContinuousLinearEquiv
  .ofMonoidHom (e.conjContinuousAlgEquiv.toMonoidHom.comp
    ((coinductionExponentialTwist π logP z).coind (subgroupSubtypeHom P)).toMonoidHom)

theorem coinducedExponentialTwistCompact_apply_of_mul (z : Fin d → ℂ)
    (f : σ.coindV (subgroupInclusionHom inf_le_right)) (g : G) (k : K) (p : P) (k' : K)
    (he : (p : G) * (k' : G) = (k : G) * g) :
    (coinducedExponentialTwistCompact hσ hPK logP hlog hP hK hπ z g f).val k =
      coinductionTwistFactor z (logP p).toAdd • π p (f.val k') := by
  change ((coinducedExponentialTwistCompactEquiv hσ hPK logP hlog hP hK hπ z).symm f).val
    ((k : G) * g) = _
  rw [← he]
  simp [coinducedExponentialTwistCompactEquiv]

/-- Compared with the zero-parameter action, the action at `z` multiplies each translated
value by the scalar evaluated at the real coordinate of `kg`. -/
theorem coinducedExponentialTwistCompact_apply (z : Fin d → ℂ)
    (f : σ.coindV (subgroupInclusionHom inf_le_right)) (g : G) (k : K) :
    (coinducedExponentialTwistCompact hσ hPK logP hlog hP hK hπ z g f).val k =
      coinductionTwistFactor z (coinductionRelativeParameter hPK logP hlog hP hK ((k : G) * g)) •
        (coinducedExponentialTwistCompact hσ hPK logP hlog hP hK hπ 0 g f).val k := by
  obtain ⟨⟨p, k'⟩, he⟩ := hPK ((k : G) * g)
  rw [coinducedExponentialTwistCompact_apply_of_mul hσ hPK logP hlog hP hK hπ z f g k p k' he,
    coinducedExponentialTwistCompact_apply_of_mul hσ hPK logP hlog hP hK hπ 0 f g k p k' he,
    ← he, coinductionRelativeParameter_mul, coinductionTwistFactor_zero_parameter, one_smul]

theorem continuous_coinducedExponentialTwistCompact_orbit (z : Fin d → ℂ)
    (f : σ.coindV (subgroupInclusionHom inf_le_right)) :
    Continuous (fun g => coinducedExponentialTwistCompact hσ hPK logP hlog hP hK hπ z g f) := by
  apply continuous_induced_rng.2
  apply ContinuousMap.continuous_of_continuous_uncurry
  let F := (coinducedExponentialTwistCompactEquiv hσ hPK logP hlog hP hK hπ z).symm f
  change Continuous (fun x : G × K => F.val ((x.2 : G) * x.1))
  exact F.val.continuous.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)

end CompactAction

end Langlands.Archimedean
