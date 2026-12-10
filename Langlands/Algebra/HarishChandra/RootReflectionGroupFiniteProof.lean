import Langlands.Algebra.HarishChandra.RootReflectionGroupFiniteStatement
import Langlands.Algebra.ReductiveCenterDerived
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.Lie.Weights.Chain

/-! # The finite action of root reflections -/

noncomputable section

universe u v

namespace Langlands.Algebra.HarishChandra

open LieAlgebra LieModule

variable {k : Type u} [Field k]
  {L : Type v} [LieRing L] [LieAlgebra k L] {H : LieSubalgebra k L}

private def adDerivation (x : L) : LieDerivation k L L :=
  LieDerivation.inner k L L (-x)

private theorem adDerivation_toLinearMap (x : L) :
    (adDerivation x).toLinearMap = ad k L x := by
  ext y
  change ⁅y, -x⁆ = ⁅x, y⁆
  rw [lie_neg, lie_skew]

variable [CharZero k]

/-- The exponential of the adjoint endomorphism of an element with nilpotent adjoint action. -/
def nilpotentAdjointExp (x : L) (hx : IsNilpotent (ad k L x)) : L ≃ₗ⁅k⁆ L := by
  letI : Module ℚ L := Module.compHom L (algebraMap ℚ k)
  exact (adDerivation x).exp (by rwa [adDerivation_toLinearMap])

theorem nilpotentAdjointExp_apply (x : L) (hx : IsNilpotent (ad k L x)) (y : L) :
    letI : Module ℚ L := Module.compHom L (algebraMap ℚ k)
    nilpotentAdjointExp x hx y = IsNilpotent.exp (ad k L x) y := by
  let : Module ℚ L := Module.compHom L (algebraMap ℚ k)
  rw [nilpotentAdjointExp, LieDerivation.exp_map_apply, adDerivation_toLinearMap]

private theorem nilpotentAdjointExp_apply_of_cube_eq_zero (x : L)
    (hx : IsNilpotent (ad k L x)) (y : L) (hy : ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0) :
    nilpotentAdjointExp x hx y = y + ⁅x, y⁆ + (2 : k)⁻¹ • ⁅x, ⁅x, y⁆⁆ := by
  let : Module ℚ L := Module.compHom L (algebraMap ℚ k)
  let A := ad k L x
  have hzero : (A ^ 3) • y = 0 := by
    change (A ^ 3) y = 0
    simpa [A, pow_succ', Module.End.mul_apply] using hy
  have hsum := IsNilpotent.exp_smul_eq_sum hzero hx
  change IsNilpotent.exp A y =
    ∑ i ∈ Finset.range 3, (i.factorial : ℚ)⁻¹ • (A ^ i) y at hsum
  rw [nilpotentAdjointExp_apply, hsum]
  norm_num [Finset.sum_range_succ, pow_succ', Module.End.mul_apply, A,
    ← Rat.cast_smul_eq_qsmul k]

/-- The involution on the Cartan associated to a normalized root and coroot. -/
def cartanReflection (α : H →ₗ[k] k) (h : H) (hα : α h = 2) : H ≃ₗ[k] H :=
  LinearEquiv.ofInvolutive (LinearMap.id - α.smulRight h) (by
    intro y
    change y - α y • h - α (y - α y • h) • h = y
    simp only [map_sub, map_smul, smul_eq_mul, hα]
    module)

/-- A normalized root reflection on the Cartan is induced by a product
of three exponentials of nilpotent inner derivations. -/
theorem exists_reflection_lieEquiv [IsAlgClosed k] [FiniteDimensional k L] [IsLieAbelian H]
    {α : H →ₗ[k] k} {h : H} {e f : L} (he : e ∈ weightSpace L ⇑α)
    (hf : f ∈ weightSpace L (-⇑α)) (hef : ⁅e, f⁆ = (h : L)) (hα : α h = 2) :
    ∃ E : L ≃ₗ⁅k⁆ L, (∀ y : H, E (y : L) = (y : L) - α y • (h : L)) ∧
      ∃ (heN : IsNilpotent (ad k L e)) (hfN : IsNilpotent (ad k L (-f))),
        E = ((nilpotentAdjointExp e heN).trans (nilpotentAdjointExp (-f) hfN)).trans
          (nilpotentAdjointExp e heN) := by
  have hα₀ : (⇑α : H → k) ≠ 0 := by
    intro hh
    exact two_ne_zero (hα.symm.trans (congrFun hh h))
  have heN : IsNilpotent (ad k L e) :=
    isNilpotent_ad_of_mem_rootSpace H hα₀ (weightSpace_le_genWeightSpace L _ he)
  have hfN : IsNilpotent (ad k L (-f)) :=
    isNilpotent_ad_of_mem_rootSpace H (neg_ne_zero.mpr hα₀)
      ((genWeightSpace L (-⇑α)).neg_mem (weightSpace_le_genWeightSpace L _ hf))
  let E := nilpotentAdjointExp e heN
  let F := nilpotentAdjointExp (-f) hfN
  have he_br (y : H) : ⁅e, (y : L)⁆ = -(α y) • e := by
    rw [← lie_skew, show ⁅(y : L), e⁆ = α y • e from (mem_weightSpace _ _).mp he y,
      neg_smul]
  have hf_br (y : H) : ⁅-f, (y : L)⁆ = -(α y) • f := by
    rw [neg_lie, lie_skew]
    exact (mem_weightSpace _ _).mp hf y
  have hE (y : H) : E (y : L) = (y : L) - α y • e := by
    rw [nilpotentAdjointExp_apply_of_cube_eq_zero _ _ _ (by
      rw [he_br, lie_smul, lie_self, smul_zero, lie_zero]),
      he_br, lie_smul, lie_self, smul_zero, smul_zero, add_zero, neg_smul, sub_eq_add_neg]
  have hF (y : H) : F (y : L) = (y : L) - α y • f := by
    have hff : ⁅-f, f⁆ = 0 := by rw [neg_lie, lie_self, neg_zero]
    rw [nilpotentAdjointExp_apply_of_cube_eq_zero _ _ _ (by
      rw [hf_br, lie_smul, hff, smul_zero, lie_zero]),
      hf_br, lie_smul, hff, smul_zero, smul_zero, add_zero, neg_smul, sub_eq_add_neg]
  have hEe : E e = e := by
    rw [nilpotentAdjointExp_apply_of_cube_eq_zero _ _ _ (by simp)]
    simp
  have hFe : F e = e + (h : L) - f := by
    have hfe : ⁅-f, e⁆ = (h : L) := by rw [neg_lie, lie_skew, hef]
    rw [nilpotentAdjointExp_apply_of_cube_eq_zero _ _ _ (by
      rw [hfe, hf_br, hα, lie_smul, neg_lie, lie_self, neg_zero, smul_zero]),
      hfe, hf_br, hα, smul_smul, mul_neg, inv_mul_cancel₀ two_ne_zero, neg_one_smul, sub_eq_add_neg]
  refine ⟨(E.trans F).trans E, ?_, heN, hfN, rfl⟩
  intro y
  change E (F (E (y : L))) = _
  rw [hE, map_sub, map_smul, hF, hFe, map_sub, map_smul, map_sub, hE, map_smul,
    map_sub, map_add, hEe, hE, hα]
  module

variable [IsAlgClosed k] [FiniteDimensional k L] [IsLieAbelian H]

local notation "D" => derivedSeries k L 1

private theorem rootReflectionGroup_lift
    (s : rootReflectionGroup H) :
    ∃ (E : L ≃ₗ⁅k⁆ L) (T : H ≃ₗ[k] H), (∀ y : H, E (y : L) = (T y : L)) ∧
      (∀ (Λ : H →ₗ[k] k) (y : H), (s.1 Λ) y = Λ (T y)) ∧
      ∀ y : H, (T y : L) - (y : L) ∈ D := by
  rcases s with ⟨s, hs⟩
  unfold rootReflectionGroup at hs
  induction hs using Subgroup.closure_induction with
  | mem s hs =>
    obtain ⟨α, h, e, f, he, hf, hef, hα, hs⟩ := hs
    obtain ⟨E, hE, _⟩ := exists_reflection_lieEquiv he hf hef hα
    let T := cartanReflection α h hα
    have hh : (h : L) ∈ D := by
      rw [← hef, derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top e) (LieSubmodule.mem_top f)
    refine ⟨E, T, hE, ?_, ?_⟩
    · intro Λ y
      rw [hs]
      change Λ y - Λ h * α y = Λ (y - α y • h)
      simp [mul_comm]
    · intro y
      change (y : L) - α y • (h : L) - (y : L) ∈ D
      rw [sub_sub_cancel_left]
      exact (D).neg_mem ((D).smul_mem _ hh)
  | one =>
    refine ⟨LieEquiv.refl, LinearEquiv.refl k H, fun _ => rfl, fun _ _ => rfl, ?_⟩
    intro y
    change (y : L) - (y : L) ∈ D
    rw [sub_self]
    exact (D).zero_mem
  | mul s t _ _ hs ht =>
    obtain ⟨E, T, hE, hT, hD⟩ := hs
    obtain ⟨E', T', hE', hT', hD'⟩ := ht
    refine ⟨E.trans E', T.trans T', fun y => ?_, fun Λ y => ?_, fun y => ?_⟩
    · change E' (E (y : L)) = (T' (T y) : L)
      rw [hE, hE']
    · change (s (t Λ)) y = Λ (T' (T y))
      rw [hT, hT']
    · change (T' (T y) : L) - (y : L) ∈ D
      exact sub_add_sub_cancel (T' (T y) : L) (T y : L) (y : L) ▸
        (D).add_mem (hD' (T y)) (hD y)
  | inv s _ hs =>
    obtain ⟨E, T, hE, hT, hD⟩ := hs
    refine ⟨E.symm, T.symm, fun y => ?_, fun Λ y => ?_, fun y => ?_⟩
    · apply E.injective
      change E (E.symm (y : L)) = E (T.symm y : L)
      rw [E.apply_symm_apply, hE, T.apply_symm_apply]
    · simpa using (hT (s.symm Λ) (T.symm y)).symm
    · simpa [neg_sub] using (D).neg_mem (hD (T.symm y))

private def roots (H : LieSubalgebra k L) : Set (H →ₗ[k] k) :=
  {α | α ≠ 0 ∧ weightSpace L ⇑α ≠ ⊥}

private theorem rootReflectionGroup_mapsTo_roots
    (s : rootReflectionGroup H) : Set.MapsTo s.1 (roots H) (roots H) := by
  obtain ⟨E, T, hE, hT, _⟩ := rootReflectionGroup_lift s
  intro β hβ
  have hn : ∃ x ∈ weightSpace L ⇑β, x ≠ 0 := by
    simpa [LieSubmodule.eq_bot_iff] using hβ.2
  obtain ⟨x, hx, hx₀⟩ := hn
  refine ⟨fun h => hβ.1 (s.1.injective (h.trans (map_zero s.1).symm)), ?_⟩
  rw [ne_eq, LieSubmodule.eq_bot_iff]
  intro hbot
  apply E.symm.toLinearEquiv.map_ne_zero_iff.mpr hx₀
  apply hbot (E.symm x)
  rw [mem_weightSpace] at hx ⊢
  intro y
  change ⁅(y : L), E.symm x⁆ = (s.1 β) y • E.symm x
  apply E.injective
  change E ⁅(y : L), E.symm x⁆ = E ((s.1 β) y • E.symm x)
  rw [E.map_lie, hE, E.apply_symm_apply, map_smul, E.apply_symm_apply, hT]
  exact hx (T y)

private theorem rootReflectionGroup_eq_one_of_fixes_roots [HasCentralRadical k L]
    (hweights : (⨆ χ : H → k, weightSpace L χ) = ⊤)
    (s : rootReflectionGroup H) (hs : ∀ α ∈ roots H, s.1 α = α) : s = 1 := by
  obtain ⟨E, T, hE, hT, hD⟩ := rootReflectionGroup_lift s
  have hdisj : Disjoint (center k L).toSubmodule (D).toSubmodule :=
    (Langlands.Algebra.isCompl_center_derived_of_radical_eq_center (radical_eq_center (R := k)
      (L := L))).disjoint
  have hcenter (y : H) : ((T y - y : H) : L) ∈ center k L := by
    rw [center, mem_maxTrivSubmodule]
    intro x
    rw [← lie_skew, neg_eq_zero]
    have hx : x ∈ ⨆ χ : H → k, weightSpace L χ := by
      rw [hweights]
      exact LieSubmodule.mem_top x
    refine LieSubmodule.iSup_induction (motive := fun z => ⁅((T y - y : H) : L), z⁆ = 0)
      _ hx ?_ (lie_zero _) (by intro a b ha hb; rw [lie_add, ha, hb, add_zero])
    intro χ z hz
    by_cases hz₀ : z = 0
    · rw [hz₀, lie_zero]
    have hχ : weightSpace L χ ≠ ⊥ := by
      intro hbot
      rw [hbot, LieSubmodule.mem_bot] at hz
      exact hz₀ hz
    let χWeight : Weight k H L :=
      ⟨χ, ne_bot_of_le_ne_bot hχ (weightSpace_le_genWeightSpace L χ)⟩
    let α : H →ₗ[k] k := χWeight
    have hα : α (T y - y) = 0 := by
      by_cases h : α = 0
      · simp [h]
      · rw [map_sub, ← hT, hs α ⟨h, hχ⟩, sub_self]
    have hbr : ⁅((T y - y : H) : L), z⁆ = χ (T y - y) • z :=
      (mem_weightSpace _ _).mp hz (T y - y)
    rw [hbr, show χ (T y - y) = 0 from hα, zero_smul]
  apply Subtype.ext
  ext Λ y
  change (s.1 Λ) y = Λ y
  rw [hT]
  congr 1
  apply sub_eq_zero.mp
  apply Subtype.ext
  exact Submodule.disjoint_def.mp hdisj _ (hcenter y) (hD y)

/-- The action of the reflection group on the finite set of nonzero adjoint weights is faithful. -/
theorem rootReflectionGroupFinite : RootReflectionGroupFiniteStatement.{u, v} := by
  intro k _ _ _ L _ _ _ _ H hH hweights
  classical
  let : IsLieAbelian H := hH
  let weights (α : roots H) : Weight k H L :=
    ⟨α.1, ne_bot_of_le_ne_bot α.2.2 (weightSpace_le_genWeightSpace L _)⟩
  let : Finite (roots H) := Finite.of_injective weights fun α β h =>
    Subtype.ext (LinearMap.coe_injective (congrArg Weight.toFun h))
  let F (s : rootReflectionGroup H) (α : roots H) : roots H :=
    ⟨s.1 α, rootReflectionGroup_mapsTo_roots s α.2⟩
  apply Finite.of_injective F
  intro s t hst
  have hfix (α : H →ₗ[k] k) (hα : α ∈ roots H) : (t⁻¹ * s : rootReflectionGroup H).1 α = α := by
    have hst' : s.1 α = t.1 α := congrArg Subtype.val (congrFun hst ⟨α, hα⟩)
    change t.1.symm (s.1 α) = α
    rw [hst', t.1.symm_apply_apply]
  exact (inv_mul_eq_one.mp (rootReflectionGroup_eq_one_of_fixes_roots hweights (t⁻¹ * s) hfix)).symm

end Langlands.Algebra.HarishChandra

