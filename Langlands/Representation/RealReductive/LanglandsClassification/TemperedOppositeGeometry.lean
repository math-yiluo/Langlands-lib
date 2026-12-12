import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntertwiningStatement
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalConjugationStatement

/-!
# The opposite parabolic pair

The opposite pair `P.opposite` has the same split part, Levi subgroup and split coordinate as
`P`; its positive roots are the negative roots of `P`, its nilradical subgroup is `N̄`, and its
half-sum of positive roots is `-ρ`.
-/

noncomputable section

set_option autoImplicit false

open private oppositePair from Langlands.Representation.RealReductive.LanglandsClassification

namespace Langlands.RealReductive.TemperedOpposite

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

variable (P : ParabolicPair R)

/-- The positive roots of the opposite pair are the negatives of the positive roots. -/
theorem mem_opposite_positiveRoots_iff (α : Module.Dual ℝ P.splitPart) :
    α ∈ P.opposite.positiveRoots ↔ α ∈ Neg.neg '' P.positiveRoots := by
  change (P.IsRoot α ∧ 0 < α (-P.regularElement)) ↔ _
  rw [map_neg, neg_pos]
  constructor
  · rintro ⟨hα, hneg⟩
    refine ⟨-α, ⟨P.isRoot_neg hα, ?_⟩, neg_neg α⟩
    simpa only [LinearMap.neg_apply, neg_pos] using hneg
  · rintro ⟨β, ⟨hβ, hpos⟩, rfl⟩
    exact ⟨P.isRoot_neg hβ, by simpa only [LinearMap.neg_apply, neg_lt_zero] using hpos⟩

theorem finrank_rootSpace_le_neg (α : Module.Dual ℝ P.splitPart) :
    Module.finrank ℝ (P.rootSpace α) ≤ Module.finrank ℝ (P.rootSpace (-α)) := by
  have hinj : Function.Injective R.dagger.linear := R.dagger.involutive.injective
  have hle : (P.rootSpace α).map R.dagger.linear ≤ P.rootSpace (-α) := by
    rintro _ ⟨X, hX, rfl⟩
    exact P.dagger_mem_rootSpace hX
  calc Module.finrank ℝ (P.rootSpace α)
      = Module.finrank ℝ ((P.rootSpace α).map R.dagger.linear) :=
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _))
    _ ≤ Module.finrank ℝ (P.rootSpace (-α)) := Submodule.finrank_mono hle

/-- Opposite restricted root spaces have the same dimension. -/
theorem finrank_rootSpace_neg (α : Module.Dual ℝ P.splitPart) :
    Module.finrank ℝ (P.rootSpace (-α)) = Module.finrank ℝ (P.rootSpace α) := by
  refine le_antisymm ?_ (finrank_rootSpace_le_neg P α)
  have h := finrank_rootSpace_le_neg P (-α)
  rwa [neg_neg] at h

/-- The half-sum of the positive roots of the opposite pair is `-ρ`. -/
theorem opposite_rho : P.opposite.rho = -P.rho := by
  have hS : {α : Module.Dual ℝ P.splitPart | α ∈ P.opposite.positiveRoots} =
      Neg.neg '' P.positiveRoots :=
    Set.ext (mem_opposite_positiveRoots_iff P)
  change (1 / 2 : ℝ) • ∑ᶠ (α : Module.Dual ℝ P.splitPart)
      (_ : α ∈ {α : Module.Dual ℝ P.splitPart | α ∈ P.opposite.positiveRoots}),
      (Module.finrank ℝ (P.rootSpace α) : ℝ) • α = -((1 / 2 : ℝ) • ∑ᶠ
        (α : Module.Dual ℝ P.splitPart) (_ : α ∈ P.positiveRoots),
        (Module.finrank ℝ (P.rootSpace α) : ℝ) • α)
  rw [hS, finsum_mem_image neg_injective.injOn]
  simp only [finrank_rootSpace_neg, smul_neg]
  rw [finsum_mem_neg_distrib, smul_neg]
  exact P.positiveRoots_finite

/-- The nilradical of the opposite pair is the opposite nilradical. -/
theorem opposite_nilradical : P.opposite.nilradical = P.oppositeNilradical := by
  change (⨆ (α : Module.Dual ℝ P.splitPart) (_ : α ∈ P.opposite.positiveRoots),
    P.rootSpace α) = ⨆ (α : Module.Dual ℝ P.splitPart) (_ : α ∈ P.negativeRoots), P.rootSpace α
  refine iSup_congr fun α => iSup_congr_Prop ?_ fun _ => rfl
  rw [mem_opposite_positiveRoots_iff]
  constructor
  · rintro ⟨β, ⟨hβ, hpos⟩, rfl⟩
    exact ⟨P.isRoot_neg hβ, by simpa only [LinearMap.neg_apply, neg_lt_zero] using hpos⟩
  · rintro ⟨hα, hneg⟩
    refine ⟨-α, ⟨P.isRoot_neg hα, ?_⟩, neg_neg α⟩
    simpa only [LinearMap.neg_apply, neg_pos] using hneg

/-- The nilradical subgroup of the opposite pair is `N̄`. -/
theorem opposite_nilradicalSubgroup :
    P.opposite.nilradicalSubgroup = P.coverNbar (MonoidHom.id G) := by
  unfold ParabolicPair.coverNbar ParabolicPair.nilradicalSubgroup
  rw [opposite_nilradical]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, RealReductiveGroup.coverOneParameter,
    ParabolicPair.oneParameterLift_id_apply, one_smul]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨Y, hY, rfl⟩
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨Y, hY, rfl⟩

/-- Every element of `G` is `k z n̄` with `k ∈ K`, `z ∈ Z_G(A)` and `n̄ ∈ N̄`. -/
theorem exists_compact_levi_opposite (g : G) :
    ∃ (k : R.maximalCompact) (z : P.leviSubgroup) (n : G), n ∈ P.coverNbar (MonoidHom.id G) ∧
      g = (k : G) * z * n := by
  obtain ⟨z, hz, n, hn, hzn⟩ :=
    P.opposite.exists_eq_mul_of_mem_inducingSubgroup (P.opposite.inducingPart g).2
  refine ⟨P.opposite.compactPart g, ⟨z, hz⟩, n, (opposite_nilradicalSubgroup P) ▸ hn, ?_⟩
  rw [mul_assoc, hzn]
  exact (P.opposite.compactPart_mul_inducingPart g).symm

section Transfer

open MeasureTheory
open scoped InnerProductSpace

theorem inner_action_inv {Q : ParabolicPair R} {σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup}
    (hσ : σ.IsUnitary) (m : Q.zeroLeviSubgroup) (a b : σ.Space) :
    ⟪a, σ.action m⁻¹ b⟫_ℂ = ⟪σ.action m a, b⟫_ℂ := by
  rw [← hσ m a (σ.action m⁻¹ b)]
  congr 1
  change (σ.action m * σ.action m⁻¹) b = b
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

/-- Right translation by `z n` with `z ∈ Z_G(A)` and `n ∈ N` in normalized induction. -/
theorem inner_apply_mul_inducing {Q : ParabolicPair R}
    {σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup} {ν : Q.ComplexDual} (hσ : σ.IsUnitary)
    {F : G → σ.Space} (hF : F ∈ Q.normalizedInductionSmooth σ ν) (y : G) (z : Q.leviSubgroup)
    {n : G} (hn : n ∈ Q.nilradicalSubgroup) (w : σ.Space) :
    ⟪w, F (y * z * n)⟫_ℂ = Complex.exp (-(ν (Q.splitCoord z) + (Q.rho (Q.splitCoord z) : ℂ))) *
      ⟪σ.action (Q.zeroLeviPart z) w, F y⟫_ℂ := by
  let s : Q.inducingSubgroup := ⟨z * n, Q.inducingSubgroup.mul_mem
    (Q.leviSubgroup_le_inducingSubgroup z.2) (Q.nilradicalSubgroup_le_inducingSubgroup hn)⟩
  have hL : Q.inducingLevi s = z := Subtype.ext (Q.inducingLevi_eq (s := s) z.2 hn rfl)
  have h := Q.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν hF y s
  change F (y * (z * n)) = _ at h
  rw [mul_assoc, h, ParabolicPair.inducingRep_apply, map_inv, hL, Q.splitCoord_inv, map_inv,
    FunLike.coe_smul, Pi.smul_apply, inner_smul_right, inner_action_inv hσ, map_neg, map_neg,
    Complex.ofReal_neg, ← neg_add]

variable {P} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}

/-- Right translation by a Levi element in normalized induction from `P`. -/
theorem inner_apply_mul_levi (hσ : σ.IsUnitary) {F : G → σ.Space}
    (hF : F ∈ P.normalizedInductionSmooth σ ν) (y : G) (z : P.leviSubgroup) (w : σ.Space) :
    ⟪w, F (y * z)⟫_ℂ = Complex.exp (-(ν (P.splitCoord z) + (P.rho (P.splitCoord z) : ℂ))) *
      ⟪σ.action (P.zeroLeviPart z) w, F y⟫_ℂ := by
  have h := inner_apply_mul_inducing hσ hF y z (one_mem _) w
  rwa [mul_one] at h

/-- Right translation by `z n̄` in normalized induction from the opposite pair. -/
theorem inner_opposite_apply_mul (hσ : σ.IsUnitary) {F : G → σ.Space}
    (hF : F ∈ P.opposite.normalizedInductionSmooth σ ν) (y : G) (z : P.leviSubgroup) {n : G}
    (hn : n ∈ P.coverNbar (MonoidHom.id G)) (w : σ.Space) :
    ⟪w, F (y * z * n)⟫_ℂ = Complex.exp (-(ν (P.splitCoord z) - (P.rho (P.splitCoord z) : ℂ))) *
      ⟪σ.action (P.zeroLeviPart z) w, F y⟫_ℂ := by
  have hn' : n ∈ P.opposite.nilradicalSubgroup := (opposite_nilradicalSubgroup P).symm ▸ hn
  have h := inner_apply_mul_inducing (Q := P.opposite) hσ hF y z hn' w
  rw [opposite_rho] at h
  rw [h]
  congr 2
  change -(ν (P.splitCoord z) + ((-P.rho (P.splitCoord z) : ℝ) : ℂ)) = _
  push_cast
  ring

/-- **Change of variables on `N̄`.** For a Levi element `z` whose conjugation of `N̄`
rescales the Haar measure by `exp (-2 ρ (H(z)))`, the scalar integral at `y z n̄₀` is the
integral at `y` against `σ(m(z)) w`, multiplied by `exp (-(ν - ρ)(H(z)))`. -/
theorem integral_inner_apply_mul_levi_mul [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
    [BorelSpace (P.coverNbar (MonoidHom.id G))] (hσ : σ.IsUnitary) {F : G → σ.Space}
    (hF : F ∈ P.normalizedInductionSmooth σ ν) (μ : Measure (P.coverNbar (MonoidHom.id G)))
    [μ.IsMulLeftInvariant] (z : P.leviSubgroup)
    (c : P.coverNbar (MonoidHom.id G) ≃ₜ P.coverNbar (MonoidHom.id G))
    (hc : ∀ n, (c n : G) = (z : G)⁻¹ * n * z)
    (hmap : Measure.map c μ = ENNReal.ofReal (Real.exp (-2 * P.rho (P.splitCoord z))) • μ)
    (y : G) (n₀ : P.coverNbar (MonoidHom.id G)) (w : σ.Space) :
    ∫ n, ⟪w, F (y * z * n₀ * n)⟫_ℂ ∂μ =
      Complex.exp (-(ν (P.splitCoord z) - (P.rho (P.splitCoord z) : ℂ))) *
        ∫ n, ⟪σ.action (P.zeroLeviPart z) w, F (y * n)⟫_ℂ ∂μ := by
  set H := P.splitCoord z
  set φ : P.coverNbar (MonoidHom.id G) → ℂ := fun n => ⟪σ.action (P.zeroLeviPart z) w, F (y * n)⟫_ℂ
  have h1 : ∫ n, ⟪w, F (y * z * n₀ * n)⟫_ℂ ∂μ = ∫ n, ⟪w, F (y * z * n)⟫_ℂ ∂μ := by
    have h := integral_mul_left_eq_self (μ := μ)
      (fun n : P.coverNbar (MonoidHom.id G) => ⟪w, F (y * z * n)⟫_ℂ) n₀
    simpa only [Subgroup.coe_mul, mul_assoc] using h
  have h2 : ∀ n : P.coverNbar (MonoidHom.id G), ⟪w, F (y * z * n)⟫_ℂ =
      Complex.exp (-(ν H + (P.rho H : ℂ))) * φ (c.symm n) := by
    intro n
    have hcs : ((c.symm n : P.coverNbar (MonoidHom.id G)) : G) = z * n * (z : G)⁻¹ := by
      have h := hc (c.symm n)
      rw [c.apply_symm_apply] at h
      rw [h]
      group
    have h : y * z * n = (y * (c.symm n : G)) * z := by
      rw [hcs]
      group
    rw [h, inner_apply_mul_levi hσ hF]
  have h3 : ∫ n, φ n ∂μ = (Real.exp (-2 * P.rho H) : ℂ) * ∫ n, φ (c.symm n) ∂μ := by
    have hm := congrArg (fun μ' => ∫ n, φ (c.symm n) ∂μ') hmap
    rw [show Measure.map c μ = Measure.map c.toMeasurableEquiv μ from rfl,
      integral_map_equiv] at hm
    simp only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.symm_apply_apply] at hm
    rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]
  rw [h1, integral_congr_ae (Filter.Eventually.of_forall h2), integral_const_mul, h3,
    ← mul_assoc]
  have hexp : Complex.exp (-(ν H - (P.rho H : ℂ))) * (Real.exp (-2 * P.rho H) : ℂ) =
      Complex.exp (-(ν H + (P.rho H : ℂ))) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]

end Transfer

end Langlands.RealReductive.TemperedOpposite
