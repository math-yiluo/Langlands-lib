import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.SplitComponentProductProof
import Langlands.Representation.RealReductive.ParabolicContraction

/-! # Positive characters with prescribed values on the split part of a parabolic pair

For a group of inner type, a real linear form `λ` on the split part `𝔞` of a parabolic pair
that vanishes on the trace-orthogonal complement of the Lie split component `𝔞_G` is
represented, under the trace form, by an element `Z = ∑ᵢ aᵢ Xᵢ` of `𝔞_G`. The weight characters
`χᵢ` of an integral weight basis `Xᵢ` of `𝔞_G` then give the continuous positive character
`c = exp (∑ᵢ aᵢ log |χᵢ|)` with `c(exp H) = exp (λ H)` for `H ∈ 𝔞`
(`ParabolicPair.exists_positiveCharacter`).

A continuous positive character is trivial on `⁰G` and on `M = ⁰Z_G(A)`. Every continuous
real character is trivial on the nilradical subgroup `N` by
`ParabolicPair.character_eq_one_of_mem_nilradicalSubgroup` (module
`Langlands.Representation.RealReductive.ParabolicInducingSlice`).
-/

set_option autoImplicit false

noncomputable section

open Filter Langlands.LinearLieGroup
open scoped Topology

open private commute_of_innerType from
  Langlands.Representation.RealReductive.SplitComponentProductProof

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

section Positive

variable {G : Type v} [Group G]

/-- A positive real unit whose square is `1` is `1`. -/
theorem eq_one_of_sq_eq_one_of_pos {x : ℝˣ} (hpos : 0 < (x : ℝ)) (h : x ^ 2 = 1) : x = 1 := by
  have h' : (x : ℝ) ^ 2 = 1 := by
    have := congrArg Units.val h
    simpa using this
  exact Units.ext ((pow_eq_one_iff_of_nonneg hpos.le two_ne_zero).mp h')

end Positive

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace RealReductiveGroup

/-- A continuous positive character is trivial on `⁰G`. -/
theorem character_eq_one_of_mem_zeroGroup {c : G →* ℝˣ} (hc : Continuous c)
    (hpos : ∀ g, 0 < (c g : ℝ)) {g : G} (hg : g ∈ R.zeroGroup) : c g = 1 :=
  eq_one_of_sq_eq_one_of_pos (hpos g) (hg c hc)

end RealReductiveGroup

namespace ParabolicPair

variable (P : ParabolicPair R)

/-- A continuous positive character is trivial on `M = ⁰Z_G(A)`. -/
theorem character_eq_one_of_mem_zeroLeviSubgroup {c : G →* ℝˣ} (hc : Continuous c)
    (hpos : ∀ g, 0 < (c g : ℝ)) {m : G} (hm : m ∈ P.zeroLeviSubgroup) : c m = 1 := by
  obtain ⟨hm', h⟩ := hm
  exact eq_one_of_sq_eq_one_of_pos (hpos m)
    (h (c.comp P.leviSubgroup.subtype) (hc.comp continuous_subtype_val))

/-- A real linear form on `𝔞` vanishing on the trace-orthogonal complement of `𝔞_G` is the
trace pairing with an element of `𝔞_G`. -/
theorem exists_lieSplitComponent_traceForm (l : Module.Dual ℝ P.splitPart)
    (hl : ∀ H : P.splitPart,
      (∀ X : R.lieSplitComponent, traceForm (H : 𝔸) (X.val : 𝔸) = 0) → l H = 0) :
    ∃ Z : R.lieSplitComponent, ∀ H : P.splitPart, l H = traceForm (H : 𝔸) (Z.val : 𝔸) := by
  let B : 𝔸 →ₗ[ℝ] 𝔸 →ₗ[ℝ] ℝ := (LinearMap.mul ℝ 𝔸).compr₂ (regularTrace 𝔸)
  let ι : R.lieSplitComponent →ₗ[ℝ] 𝔸 :=
    R.lieAlgebra.toSubmodule.subtype ∘ₗ R.lieSplitComponent.subtype
  let Φ : R.lieSplitComponent →ₗ[ℝ] Module.Dual ℝ P.splitPart :=
    (B.compl₁₂ P.splitPart.subtype ι).flip
  have hΦ (Z : R.lieSplitComponent) (H : P.splitPart) :
      Φ Z H = traceForm (H : 𝔸) (Z.val : 𝔸) := by
    change regularTrace 𝔸 ((H : 𝔸) * (Z.val : 𝔸)) = _
    rw [regularTrace_apply]
    rfl
  have hmem : l ∈ (LinearMap.range Φ).dualCoannihilator.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro H hH
    rw [Submodule.mem_dualCoannihilator] at hH
    exact hl H fun X => (hΦ X H).symm.trans (hH _ (LinearMap.mem_range_self Φ X))
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at hmem
  obtain ⟨Z, hZ⟩ := hmem
  exact ⟨Z, fun H => by rw [← hZ, hΦ]⟩

/-- **A positive character with prescribed values on `A`.** For a group of inner type and a
real linear form `l` on `𝔞` vanishing on the trace-orthogonal complement of `𝔞_G`, there is a
continuous positive character `c` of `G` with `c(exp H) = exp (l H)` for every `H ∈ 𝔞`. -/
theorem exists_positiveCharacter (hR : R.IsInnerType) (l : Module.Dual ℝ P.splitPart)
    (hl : ∀ H : P.splitPart,
      (∀ X : R.lieSplitComponent, traceForm (H : 𝔸) (X.val : 𝔸) = 0) → l H = 0) :
    ∃ c : G →* ℝˣ, Continuous c ∧ (∀ g, 0 < (c g : ℝ)) ∧
      ∀ H : P.splitPart, (c (R.exp ⟨H, P.splitPart_le H.2⟩) : ℝ) = Real.exp (l H) := by
  obtain ⟨Z, hZ⟩ := P.exists_lieSplitComponent_traceForm l hl
  obtain ⟨d, b, hb⟩ := R.exists_integralWeightBasis
  have hcomm : ∀ (g : G) (i : Fin d), Commute (R.toUnits g : 𝔸) (R.splitBasisFamily b i) :=
    fun g i => commute_of_innerType R hR g (b i)
  let χ := R.splitWeightCharacter b hcomm
  let L : G → ℝ := fun g => ∑ i, b.repr Z i * characterLog (χ i) g
  have hL1 : L 1 = 0 := by simp [L]
  have hLmul (g h : G) : L (g * h) = L g + L h := by
    simp only [L, characterLog_mul, mul_add, Finset.sum_add_distrib]
  let c : G →* ℝˣ :=
    { toFun := fun g => Units.mk0 (Real.exp (L g)) (Real.exp_pos _).ne'
      map_one' := Units.ext (by simp [hL1])
      map_mul' := fun g h => Units.ext (by simp [hLmul, Real.exp_add]) }
  have hLcont : Continuous L := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_characterLog _ (R.continuous_splitWeightCharacter b hcomm i))
  refine ⟨c, ?_, fun g => Real.exp_pos _, fun H => ?_⟩
  · apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    exact Real.continuous_exp.comp hLcont
  · change Real.exp (L _) = _
    congr 1
    have hp : (⟨H, P.splitPart_le H.2⟩ : R.lieAlgebra) ∈ R.pSpace :=
      R.mem_pSpace.mpr (P.dagger_eq _ H.2)
    have hχ (i : Fin d) : characterLog (χ i) (R.exp ⟨H, P.splitPart_le H.2⟩) =
        regularTrace 𝔸 (R.splitBasisFamily b i * (H : 𝔸)) :=
      R.characterLog_splitWeightCharacter_exp b hcomm hb i ⟨_, hp⟩
    let ι : R.lieSplitComponent →ₗ[ℝ] 𝔸 :=
      R.lieAlgebra.toSubmodule.subtype ∘ₗ R.lieSplitComponent.subtype
    have hZsum : ((Z : R.lieAlgebra) : 𝔸) = ∑ i, b.repr Z i • R.splitBasisFamily b i := by
      change ι Z = _
      conv_lhs => rw [← b.sum_repr Z]
      rw [map_sum]
      simp only [map_smul]
      rfl
    have hcz : Commute ((Z : R.lieAlgebra) : 𝔸) (H : 𝔸) :=
      R.commute_of_mem_lieSplitComponent Z.2 ⟨H, P.splitPart_le H.2⟩
    rw [hZ H]
    simp only [L, hχ]
    change _ = LinearMap.trace ℝ 𝔸 (LinearMap.mulLeft ℝ ((H : 𝔸) * ((Z : R.lieAlgebra) : 𝔸)))
    rw [← hcz.eq, ← regularTrace_apply, hZsum, Finset.sum_mul, map_sum]
    simp only [smul_mul_assoc, map_smul, smul_eq_mul]

end ParabolicPair

end Langlands.RealReductive
