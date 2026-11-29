import Langlands.BushnellKutzko.PositiveDepthCharacterStepReduction
import Langlands.BushnellKutzko.SimpleCharacterCovarianceCalculation
import Langlands.BushnellKutzko.SimpleCharacterJNormalizer
import Langlands.BushnellKutzko.SimpleStratumAdjointLayers

/-! # Conjugation of a trace-twisted simple character at positive depth -/

open ValuativeRel
open scoped Pointwise

noncomputable section

namespace Langlands.BushnellKutzko

universe uF uV

local notation "H[" S "," q "]" => simpleHGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q)
local notation "C[" ψ "," S "," q "]" => simpleCharacters ψ (Stratum.chain S) (Stratum.n S)
  (Stratum.b S) (Stratum.DefiningSequenceChoice.tail q)

/-- BK93 (8.1.12). Conjugation by `1 + x` preserves the domain and
changes the twist coefficient from `c` to `c + a_β(x)`. In the scalar case
the commutator is zero and the level serves as a finite cutoff. -/
def PositiveDepthTwistConjugationStatement : Prop :=
  ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (V : Type uV) [AddCommGroup V] [Module F V]
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (S : Stratum 𝒪[F] F V), S.IsSimple → ∀ (q : S.DefiningSequenceChoice) (j : ℕ),
    S.r = (j : ℤ) + 1 → ∀ θ ∈ C[ψF,S,q] j,
    ∀ c : S.chain.endFiltration (-((j + 1 : ℕ) : ℤ)),
    let r := finiteCriticalDepth S.chain S.n S.b
    ∀ x ∈ mixedAdjointLattice S.chain S.b (r - ((j + 1 : ℕ) : ℤ)) (-r),
      ∃ (u : (Module.End F V)ˣ) (hc : (c : Module.End F V) + adjointMap F S.b x ∈
          S.chain.endFiltration (-((j + 1 : ℕ) : ℤ))),
        (u : Module.End F V) = 1 + x ∧
        u ∈ Subgroup.normalizer (H[S,q] (j + 1) : Set (Module.End F V)ˣ) ∧
        ∀ (g : H[S,q] (j + 1)) (hg : u * (g : (Module.End F V)ˣ) * u⁻¹ ∈ H[S,q] (j + 1)),
          traceTwistedCharacter ψF hψ S q j θ c ⟨_, hg⟩ =
            traceTwistedCharacter ψF hψ S q j θ ⟨_, hc⟩ g

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

private theorem positiveDepth_mixed_conjugationRatio
    (ψF : AddChar F ℂ) (hψ : IsBKAdditiveCharacter ψF)
    (S : Stratum 𝒪[F] F V) (hS : S.IsSimple) (q : S.DefiningSequenceChoice)
    {j : ℕ} (hj : S.r = (j : ℤ) + 1)
    {θ : H[S,q] (j + 1) →* ℂˣ} (hθ : θ ∈ C[ψF,S,q] j)
    {u : G} (hu : (u : A) - 1 ∈ mixedAdjointLattice S.chain S.b
      (finiteCriticalDepth S.chain S.n S.b - ((j + 1 : ℕ) : ℤ))
      (-finiteCriticalDepth S.chain S.n S.b)) :
    u ∈ Subgroup.normalizer (H[S,q] (j + 1) : Set G) ∧ characterConjugationRatio ψF S.b θ u := by
  have h0 : 0 ≤ S.r := by omega
  let S₀ := S.atDepthZero (h0.trans_lt S.r_lt_n)
  let q₀ := q.atDepthZero h0
  have hS₀ := Stratum.isSimple_atDepthZero hS h0
  let r₀ := finiteCriticalDepth S.chain S.n S.b
  have hlt : S.r < r₀ := lt_finiteCriticalDepth_of_criticalExponent_lt S.r_lt_n hS.2
  have hk : 1 ≤ (r₀ - ((j + 1 : ℕ) : ℤ)).toNat := by omega
  by_cases hb : elementAlgebra S.b = ⊥
  · have huU : u ∈ S.chain.unitFiltration (r₀ - ((j + 1 : ℕ) : ℤ)).toNat :=
      (S.chain.mem_unitFiltration_of_sub_one_iff hk).mpr (by
        rw [Int.toNat_of_nonneg (by omega)]
        exact hu.1)
    have hb' : S.b ∈ (⊥ : Subalgebra F A) := hb ▸ Algebra.self_mem_adjoin_singleton F S.b
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hb'
    have hcomm : S.b * (u : A) = (u : A) * S.b := ha ▸ Algebra.commutes a (u : A)
    have hnorm : u ∈ characterNormalizerSubgroup θ := by
      change u ∈ characterNormalizer θ
      rw [(simpleCharacterIntertwining_of_scalar ψF S q hb j hθ).2]
      refine Set.mem_mul.mpr ⟨1, by simp [simpleCharacterIntertwiningFactor, hb], u, ?_, one_mul u⟩
      exact relativeUnitFiltration_le_relativeOrderNormalizer S.chain S.b _ ⟨hcomm, huU⟩
    refine ⟨hnorm.1, characterConjugationRatio_of_intertwining ψF S.b θ hnorm.2 ?_⟩
    have heq : (↑u⁻¹ : A) * S.b * (u : A) - S.b = 0 := by
      rw [mul_assoc, hcomm, ← mul_assoc, Units.inv_mul, one_mul, sub_self]
    intro g
    simp [heq, elementCharacter_apply]
  · obtain ⟨r, -, hrn, hcrit⟩ := criticalDepth_of_simple S₀ rfl hS₀ q₀ hb
    have hfd : r₀ = r := finiteCriticalDepth_of_criticalExponent_eq S.chain S.n r S.b hcrit
    have hjr : j + 1 < r := by omega
    have hUmixed : (u : A) - 1 ∈ mixedAdjointLattice S.chain S.b (r - (j + 1) : ℕ) (-(r : ℤ)) := by
      rw [Nat.cast_sub hjr.le, ← hfd]
      exact hu
    let d := max j (r / 2)
    have hdr : d < r := by dsimp [d]; omega
    have hdn : (d : ℤ) < S₀.n := (Int.ofNat_lt.mpr hdr).trans_le hrn
    have hdc : ((d : ℤ) : WithTop ℤ) < simpleCriticalDepth S₀.chain S₀.b := by
      rw [SimpleStratumLattice.simpleCriticalDepth_eq _ hcrit, WithTop.coe_lt_coe]
      exact_mod_cast hdr
    have hθd := simpleCharacters_restrict_forward ψF S₀ rfl hS₀ q₀
      (le_max_left j (r / 2)) hdn hdc hθ
    have hcomm := simpleCharacterCommutatorAt ψF hψ S₀ rfl hS₀ q₀ hcrit
      (le_max_right j (r / 2)) hdr hθd
    have hHJ := (simpleStratumGroupProperties F V S₀ rfl hS₀ q₀).2.2.2.1 (j + 1) |>.1
    have hhalf : (j + 1) / 2 ≤ j := by omega
    exact simpleCharacterConjugationRatio_of_mixed S₀.chain ψF S₀.b _ hjr hhalf _
      hHJ θ hcomm hUmixed

set_option maxHeartbeats 1000000 in
theorem positiveDepthTwistConjugation : PositiveDepthTwistConjugationStatement.{uF, uV} := by
  intro F _ _ _ _ V _ _ ψF hψ S hS q j hj θ hθ c r x hx
  let k := (r - ((j + 1 : ℕ) : ℤ)).toNat
  have hr : S.r < r := lt_finiteCriticalDepth_of_criticalExponent_lt S.r_lt_n hS.2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hcast : (k : ℤ) = r - ((j + 1 : ℕ) : ℤ) := Int.toNat_of_nonneg (by omega)
  have hxp : x ∈ S.chain.endFiltration k := hcast.symm ▸ hx.1
  obtain ⟨u, huU, hu⟩ := S.chain.exists_mem_unitFiltration hk hxp
  have hu' : (u : Module.End F V) - 1 = x := by rw [hu]; abel
  have hxad : adjointMap F S.b x ∈ S.chain.endFiltration (-((j + 1 : ℕ) : ℤ)) := by
    have hxa := hx.2
    change adjointMap F S.b x ∈ S.chain.endFiltration (r - ((j + 1 : ℕ) : ℤ) + -r) at hxa
    rwa [show r - ((j + 1 : ℕ) : ℤ) + -r = -((j + 1 : ℕ) : ℤ) by abel] at hxa
  obtain ⟨hnorm, hratio⟩ := positiveDepth_mixed_conjugationRatio ψF hψ S hS q hj hθ (hu'.symm ▸ hx)
  refine ⟨u, add_mem c.2 hxad, hu, hnorm, ?_⟩
  intro g hg
  have hgU := simpleHGroup_le_unitFiltration S.chain S.n S.b q.tail (j + 1) g.prop
  have hparam : (↑u⁻¹ : Module.End F V) * S.b * (u : Module.End F V) - S.b =
      adjointMap F S.b x + ((↑u⁻¹ : Module.End F V) - 1) * adjointMap F S.b x := by
    rw [← hu']
    change (↑u⁻¹ : Module.End F V) * S.b * (u : Module.End F V) - S.b =
      (S.b * ((u : Module.End F V) - 1) - ((u : Module.End F V) - 1) * S.b) +
        ((↑u⁻¹ : Module.End F V) - 1) *
          (S.b * ((u : Module.End F V) - 1) - ((u : Module.End F V) - 1) * S.b)
    have huinv : (↑u⁻¹ : Module.End F V) * (u : Module.End F V) = 1 := Units.inv_mul u
    simp only [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, huinv]
    abel
  have herror := S.chain.mul_mem_endFiltration (S.chain.unitFiltration k |>.inv_mem huU).2.2 hxad
  have htriv := elementCharacter_eq_one_of_depth S.chain ψF hψ herror (by omega) hgU
  have hcfix := elementCharacter_conj_eq_of_depth S.chain ψF hψ c.2 hk (by omega) huU hgU
  apply Units.ext
  simp only [traceTwistedCharacter, MonoidHom.mul_apply, Units.val_mul, MonoidHom.comp_apply,
    filtrationTraceCharacter_apply]
  change (θ ⟨_, hg⟩ : ℂ) * elementCharacter (traceCharacter ψF) (c : Module.End F V)
    (u * (g : (Module.End F V)ˣ) * u⁻¹) = (θ g : ℂ) *
      elementCharacter (traceCharacter ψF) ((c : Module.End F V) + adjointMap F S.b x)
        (g : (Module.End F V)ˣ)
  rw [hratio g hg, hparam, elementCharacter_add, htriv, mul_one, hcfix, elementCharacter_add,
    mul_assoc, mul_comm (elementCharacter (traceCharacter ψF) (adjointMap F S.b x)
      (g : (Module.End F V)ˣ))]

end Langlands.BushnellKutzko
