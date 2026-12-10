import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairReductionProof
import Langlands.Representation.NormalizedIntertwining.NormalizedValueUniqueness
import Langlands.Representation.NormalizedIntertwining.PresentationCalculus

/-!
# Residues along a polar hyperplane vanish at points of holomorphy

If a rational family `Q` presents `a · N` for a regular function `a` vanishing at `s`, and
`N` is regular at `s`, then the cleared numerator of `Q` vanishes at `s`. For the normalized
operator `N(σ, π, ·)` and the polar factor `1 - q^((s_i - s_j) - (t_i - t_j))` of the
hyperplane `t_i - t_j = s_i - s_j`, this says that the residue of `N(σ, π, ·)` along the
hyperplane vanishes at a point of holomorphy. See the paired Markdown.
-/

noncomputable section

open Filter
open scoped Topology

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

namespace RationalFamily

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B B' : BlockShape N} {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'}
  {ι : Type} [Fintype ι] {θ : (ι → ℂ) → Fin B.length → ℂ}
  {θ' : (ι → ℂ) → Fin B'.length → ℂ}

/-- Let `P₀`, `P` present the same family (`P.den · P₀.num = P₀.den · P.num`), let `a` be a
regular function, and let `Q` present `a` times that family
(`P₀.den · Q.num = Q.den · a · P₀.num`). Then `Q.den · a · P.num = P.den · Q.num` at every
parameter. -/
theorem smul_cross_eq_of_cross_eq (P₀ P Q : RationalFamily π π' θ θ')
    (a : RegularFunction T ι)
    (hP : ∀ t, P.denAt t • P₀.num t = P₀.denAt t • P.num t)
    (hQ : ∀ t, P₀.denAt t • Q.num t = (Q.denAt t * regularEval T a t) • P₀.num t) (t : ι → ℂ) :
    (Q.denAt t * regularEval T a t) • P.num t = P.denAt t • Q.num t := by
  have hb : ∃ t, regularEval T (1 : RegularFunction T ι) t * P.denAt t ≠ 0 := by
    obtain ⟨t, ht⟩ := P.den_ne_zero
    exact ⟨t, by rw [regularEval_one, one_mul]; exact ht⟩
  let R := P.scale a 1 hb
  obtain ⟨t₀, ht₀⟩ := P₀.den_ne_zero
  have hopen : ∀ᶠ t in 𝓝 t₀, P₀.denAt t ≠ 0 :=
    ((Langlands.NormalizedIntertwining.continuous_denAt P₀).continuousAt).eventually_ne ht₀
  have hR : ∀ t, Q.denAt t • R.num t = R.denAt t • Q.num t := by
    refine R.cross_eq_of_eventually_cross_eq Q (t₀ := t₀) ?_
    filter_upwards [hopen] with u hu
    rw [scale_num, scale_denAt, regularEval_one, one_mul]
    apply smul_right_injective _ hu
    simp only
    rw [smul_comm (P₀.denAt u) (Q.denAt u), smul_comm (P₀.denAt u) (regularEval T a u),
      ← hP u, smul_comm (P₀.denAt u) (P.denAt u), hQ u, smul_smul, smul_smul, smul_smul]
    ring_nf
  have h := hR t
  rw [scale_num, scale_denAt, regularEval_one, one_mul, smul_smul] at h
  exact h

/-- If `P` is regular at `s` and presents the same family as `P₀`, and `Q` presents `a`
times that family for a regular function `a` vanishing at `s`, then the numerator of `Q`
vanishes at `s`. -/
theorem num_eq_zero_of_cross_eq (P₀ P Q : RationalFamily π π' θ θ')
    (a : RegularFunction T ι) {s : ι → ℂ}
    (hP : ∀ t, P.denAt t • P₀.num t = P₀.denAt t • P.num t)
    (hQ : ∀ t, P₀.denAt t • Q.num t = (Q.denAt t * regularEval T a t) • P₀.num t)
    (hreg : P.IsRegularAt s) (ha : regularEval T a s = 0) : Q.num s = 0 := by
  have h := smul_cross_eq_of_cross_eq P₀ P Q a hP hQ s
  rw [ha, mul_zero, zero_smul] at h
  exact (smul_eq_zero.mp h.symm).resolve_left hreg

/-- Under the hypotheses of `num_eq_zero_of_cross_eq`, the value of `Q` vanishes at `s`. -/
theorem value_eq_zero_of_cross_eq (P₀ P Q : RationalFamily π π' θ θ')
    (a : RegularFunction T ι) {s : ι → ℂ}
    (hP : ∀ t, P.denAt t • P₀.num t = P₀.denAt t • P.num t)
    (hQ : ∀ t, P₀.denAt t • Q.num t = (Q.denAt t * regularEval T a t) • P₀.num t)
    (hreg : P.IsRegularAt s) (ha : regularEval T a s = 0) : Q.value s = 0 := by
  rw [value, num_eq_zero_of_cross_eq P₀ P Q a hP hQ hreg ha, smul_zero]

end RationalFamily

section Polar

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {ι : Type} [Fintype ι] [DecidableEq ι]

variable (T) in
/-- The regular function `t ↦ 1 - q^(-((t_i - t_j) - (s_i - s_j)))`, `q` the residue
cardinality. It vanishes at `t = s`; for `i ≠ j` it vanishes exactly on the hyperplanes
`t_i - t_j ∈ s_i - s_j + (2πi / log q) ℤ`, and for `i = j` it is identically zero. -/
def pairPolarFactor (i j : ι) (s : ι → ℂ) : RegularFunction T ι :=
  1 - algebraMap ℂ (RegularFunction T ι)
      (RankinSelberg.spectralPoint T.residueCardinality (-(s i - s j))) *
    evalRegular T (pairUniformizer T i j)

theorem regularEval_pairPolarFactor (i j : ι) (s t : ι → ℂ) :
    regularEval T (pairPolarFactor T i j s) t =
      1 - RankinSelberg.spectralPoint T.residueCardinality ((t i - t j) - (s i - s j)) := by
  change regularEvalHom T t (pairPolarFactor T i j s) = _
  simp only [pairPolarFactor, map_sub, map_one, map_mul, regularEvalHom_apply,
    regularEval_algebraMap, regularEval_pairUniformizer, ← spectralPoint_add]
  congr 2
  ring

theorem regularEval_pairPolarFactor_self (i j : ι) (s : ι → ℂ) :
    regularEval T (pairPolarFactor T i j s) s = 0 := by
  rw [regularEval_pairPolarFactor, sub_self, RankinSelberg.spectralPoint, neg_zero,
    Complex.cpow_zero, sub_self]

end Polar

section Normalized

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {N : ℕ} {B : BlockShape N} {σ : Equiv.Perm (Fin B.length)}
  {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}

/-- At a point `s` where `N(σ, π, ·)` is holomorphic, a family `Q` presenting
`a · N(σ, π, ·)` for a regular function `a` vanishing at `s` (cleared against a normalized
presentation `P₀`) has value zero at `s`. -/
theorem value_eq_zero_of_isNormalizedHolomorphicAt
    {P₀ Q : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (a : RegularFunction F.canonicalTopologicalData (Fin B.length)) {s : Fin B.length → ℂ}
    (hhol : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν σ π s)
    (hP₀ : IsNormalizedPresentation.{uF, uV} F ψ ν σ π P₀)
    (hQ : ∀ t, P₀.denAt t • Q.num t =
      (Q.denAt t * regularEval F.canonicalTopologicalData a t) • P₀.num t)
    (ha : regularEval F.canonicalTopologicalData a s = 0) : Q.value s = 0 := by
  refine Exists.elim hhol fun P hP => ?_
  exact RationalFamily.value_eq_zero_of_cross_eq P₀ P Q a
    (normalizedPresentation_cross_eq.{uF, uV} hP₀ hP.1) hQ hP.2 ha

/-- At a point `s` where `N(σ, π, ·)` is holomorphic, the residue of `N(σ, π, ·)` along the
hyperplane `t_i - t_j = s_i - s_j` vanishes: a family `Q` with
`P₀.den · Q.num = Q.den · (1 - q^(-((t_i - t_j) - (s_i - s_j)))) · P₀.num` for a normalized
presentation `P₀` has value zero at `s`. -/
theorem polarResidue_eq_zero_of_isNormalizedHolomorphicAt
    {P₀ Q : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (i j : Fin B.length) {s : Fin B.length → ℂ}
    (hhol : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν σ π s)
    (hP₀ : IsNormalizedPresentation.{uF, uV} F ψ ν σ π P₀)
    (hQ : ∀ t, P₀.denAt t • Q.num t =
      (Q.denAt t * (1 - RankinSelberg.spectralPoint
        F.canonicalTopologicalData.residueCardinality ((t i - t j) - (s i - s j)))) •
        P₀.num t) : Q.value s = 0 := by
  have hQ' : ∀ t, P₀.denAt t • Q.num t =
      (Q.denAt t * regularEval F.canonicalTopologicalData
        (pairPolarFactor F.canonicalTopologicalData i j s) t) • P₀.num t := fun t => by
    rw [regularEval_pairPolarFactor]
    exact hQ t
  exact value_eq_zero_of_isNormalizedHolomorphicAt.{uF, uV} (ψ := ψ) (ν := ν) (σ := σ) (π := π)
    (P₀ := P₀) (Q := Q) (pairPolarFactor F.canonicalTopologicalData i j s) hhol hP₀ hQ'
    (regularEval_pairPolarFactor_self i j s)

end Normalized

end Langlands.NormalizedIntertwining
