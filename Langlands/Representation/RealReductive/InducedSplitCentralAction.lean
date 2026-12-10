import Langlands.Representation.RealReductive.InducedTraceHolomorphyStatement
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.ZeroReductiveProjection
import Langlands.Representation.Archimedean.StandardModule

/-!
# The split component acts on induced representations by a character

For a group of inner type, the split component `A_G = exp 𝔰` is central. On the normalized
induced representation `Ind_{MAN}^G(σ ⊗ e^ν ⊗ 1)` of a parabolic pair `P`, the element `exp H`,
`H ∈ 𝔰`, acts by the scalar `e^{ν(H)}`, where `H` is read in the split part `𝔞` of `P` through
`P.centralSplitInclusion`. The half-sum `ρ` of positive roots vanishes on `𝔰`.
-/

noncomputable section

open MeasureTheory

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

namespace ParabolicPair

variable (P : ParabolicPair R)

@[simp]
theorem coe_centralSplitInclusion (H : R.lieSplitComponent) :
    ((P.centralSplitInclusion H : P.splitPart) : 𝔸) = ((H : R.lieAlgebra) : 𝔸) :=
  rfl

/-- **Restricted roots vanish on `𝔰`**: an element `H` of `𝔰` commutes with every element of
the Lie algebra, so `[H, Y] = α(H) Y` for a nonzero root vector `Y` forces `α(H) = 0`. -/
theorem IsRoot.apply_centralSplitInclusion {α : Module.Dual ℝ P.splitPart} (hα : P.IsRoot α)
    (H : R.lieSplitComponent) : α (P.centralSplitInclusion H) = 0 := by
  obtain ⟨Y, hY, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  rw [rootSpace, Submodule.mem_inf, Submodule.mem_iInf] at hY
  obtain ⟨hYl, hYk⟩ := hY
  have hk := hYk (P.centralSplitInclusion H)
  rw [LinearMap.mem_ker] at hk
  have hcomm : ((H : R.lieAlgebra) : 𝔸) * Y = Y * ((H : R.lieAlgebra) : 𝔸) :=
    (R.commute_of_mem_lieSplitComponent H.property ⟨Y, hYl⟩).eq
  simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.smul_apply, LinearMap.id_apply, coe_centralSplitInclusion, hcomm, sub_self,
    zero_sub, neg_eq_zero] at hk
  exact (smul_eq_zero.mp hk).resolve_right hY0

/-- **`ρ` vanishes on `𝔰`**: each positive root does (`IsRoot.apply_centralSplitInclusion`). -/
theorem rho_centralSplitInclusion (H : R.lieSplitComponent) :
    P.rho (P.centralSplitInclusion H) = 0 := by
  have key : (∑ᶠ (α : Module.Dual ℝ P.splitPart) (_ : α ∈ P.positiveRoots),
      (Module.finrank ℝ (P.rootSpace α) : ℝ) • α) (P.centralSplitInclusion H) = 0 := by
    refine finsum_mem_induction
      (p := fun φ : Module.Dual ℝ P.splitPart => φ (P.centralSplitInclusion H) = 0) ?_ ?_ ?_
    · simp
    · intro φ ψ hφ hψ
      simp only [LinearMap.add_apply, hφ, hψ, add_zero]
    · intro α hα
      simp only [LinearMap.smul_apply, IsRoot.apply_centralSplitInclusion P hα.1 H, smul_zero]
  rw [rho, LinearMap.smul_apply, key, smul_zero]

variable (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

/-- **`exp H`, `H ∈ 𝔰`, acts on the smooth induced vectors by `e^{ν(H)}`.** Since `exp H` is
central, `F((exp H)⁻¹ x) = F(x exp(-H))`, and `exp(-H)` is the element `exp X` of `A` for
`X = -H ∈ 𝔞`. The covariance `F(x a) = a^{-(ν + ρ)} F(x)` of the induced picture and
`ρ(H) = 0` give the factor `e^{ν(H)}`. -/
theorem normalizedInductionTranslation_exp_lieSplitComponent (hR : R.IsInnerType)
    (H : R.lieSplitComponent) (F : P.normalizedInductionSmooth σ ν) :
    P.normalizedInductionTranslation σ ν (R.exp H.val) F =
      Complex.exp (ν (P.centralSplitInclusion H)) • F := by
  apply Subtype.ext
  funext x
  rw [normalizedInductionTranslation_apply]
  have hcen : (R.exp H.val)⁻¹ ∈ Subgroup.center G :=
    R.splitComponent_le_center hR (R.splitComponent.inv_mem (R.exp_mem_splitComponent H.property))
  have hx : (R.exp H.val)⁻¹ * x =
      x * ((1 : P.coverM (MonoidHom.id G)) : G) *
        P.coverA (MonoidHom.id G) (-(P.centralSplitInclusion H)) *
        ((1 : P.coverN (MonoidHom.id G)) : G) := by
    rw [coverA_id, OneMemClass.coe_one, OneMemClass.coe_one, mul_one, mul_one,
      ← Subgroup.mem_center_iff.mp hcen x, ← R.exp_neg]
    congr 2
  have h := (F.2).2 x 1 (-(P.centralSplitInclusion H)) 1
  rw [← hx, inv_one, map_one, one_apply_eq_self] at h
  rw [h, map_neg, map_neg, P.rho_centralSplitInclusion H, neg_zero, Complex.ofReal_zero,
    add_zero, neg_neg]
  rfl

/-- **`exp H`, `H ∈ 𝔰`, acts on the normalized induced representation by `e^{ν(H)}`**, for a
group of inner type. -/
theorem normalizedInductionRep_exp_lieSplitComponent (hR : R.IsInnerType)
    (H : R.lieSplitComponent) (x : P.normalizedInductionSpace σ ν) :
    P.normalizedInductionRep σ ν (R.exp H.val) x =
      Complex.exp (ν (P.centralSplitInclusion H)) • x := by
  have hop : P.normalizedInductionRep σ ν (R.exp H.val) =
      Complex.exp (ν (P.centralSplitInclusion H)) •
        ContinuousLinearMap.id ℂ (P.normalizedInductionSpace σ ν) := by
    apply P.ext_of_normalizedInductionEmbed σ ν
    intro F
    rw [normalizedInductionRep_embed, normalizedInductionTranslation_exp_lieSplitComponent P σ ν hR,
      map_smul]
    rfl
  rw [hop]
  rfl

/-- **The central character of an induced representation on `A_G`.** If the normalized induced
representation has a central character `ωZ` and a nonzero vector, then
`ωZ(exp H) = e^{ν(H)}` for every `H ∈ 𝔰`. -/
theorem centralCharacter_exp_lieSplitComponent (hR : R.IsInnerType)
    {ωZ : Subgroup.center G →* ℂˣ}
    (hω : HasCentralCharacter R
      (Langlands.Archimedean.linearRepresentation (P.normalizedInductionRep σ ν)) ωZ)
    [Nontrivial (P.normalizedInductionSpace σ ν)] (H : R.lieSplitComponent) :
    (ωZ ⟨R.exp H.val, R.splitComponent_le_center hR (R.exp_mem_splitComponent H.property)⟩ :
      ℂ) = Complex.exp (ν (P.centralSplitInclusion H)) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : P.normalizedInductionSpace σ ν)
  have h1 := hω ⟨R.exp H.val, R.splitComponent_le_center hR (R.exp_mem_splitComponent H.property)⟩ x
  have h2 := P.normalizedInductionRep_exp_lieSplitComponent σ ν hR H x
  change P.normalizedInductionRep σ ν (R.exp H.val) x = _ at h1
  rw [h2] at h1
  exact (smul_left_injective ℂ hx h1).symm

end ParabolicPair

end Langlands.RealReductive
