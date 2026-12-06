import Langlands.Shimura.PEL.HarrisGKDeterminationGeometry
import Langlands.Shimura.PEL.HarrisNormOneMaximalCompact
import Langlands.Shimura.Unitary.HarrisRankOneCompactPicture

/-! # The rank-one compact factorization on the signed norm-one group -/

set_option autoImplicit false
set_option quotPrecheck false

noncomputable section

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution NumberField Langlands.CompactRepresentativeWeights Langlands.FiniteVectors
open scoped Classical

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {Φ : (E →+* ℝ) → (F →+* ℂ)}

section CompactSubgroup

variable {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Kc" => harrisNormOneCompact D C
local notation "K₀" => harrisCompactFactor D C

/-- The compact subgroup in the norm-one group and the multiplier-one factor
in the full real group are the same topological group. -/
def harrisNormOneCompactEquivCompactFactor : Kc ≃ₜ* K₀ := by
  let e : Kc ≃* K₀ :=
    { toFun := fun k =>
        ⟨k.val.val, k.property, multiplier_eq_one_of_mem D C k.val.val k.property k.val.property⟩
      invFun := fun k => ⟨⟨k.val, by
        change (multiplier σ k.val) ^ 2 = 1
        rw [show multiplier σ k.val = 1 from k.property.2, one_pow]⟩, k.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact
    { toMulEquiv := e
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

variable [Module.Finite ℚ A] in
/-- Finite left-translation weights are uniformly dense on the norm-one
compact subgroup. -/
theorem dense_harrisNormOneCompact_finiteWeights :
    Dense (finiteWeights (K := Kc) : Set C(Kc, ℂ)) := by
  let e := harrisNormOneCompactEquivCompactFactor D C
  let L : C(K₀, ℂ) →L[ℂ] C(Kc, ℂ) :=
    ContinuousMap.compCLM ℂ ℂ ⟨e, e.continuous⟩
  let ρ : Representation ℂ Kc C(K₀, ℂ) := (leftRegular (K := K₀)).comp e.toMonoidHom
  let T : ρ.IntertwiningMap (leftRegular (K := Kc)) :=
    ⟨L.toLinearMap, fun k => by
      apply LinearMap.ext
      intro a
      ext j
      change a ((e k)⁻¹ * e j) = a (e (k⁻¹ * j))
      rw [_root_.map_mul e, map_inv e]⟩
  have hsurj : Function.Surjective L := by
    intro a
    refine ⟨a.comp ⟨e.symm, e.symm.continuous⟩, ?_⟩
    ext k
    change a (e.symm (e k)) = a k
    rw [e.symm_apply_apply]
  intro a
  obtain ⟨b, rfl⟩ := hsurj a
  refine map_mem_closure L.continuous (dense_harrisCompactFactor_finiteWeights D C b) ?_
  intro f hf
  have he : orbitSpan ρ f = orbitSpan (leftRegular (K := K₀)) f := by
    unfold orbitSpan
    congr 1
    exact e.surjective.range_comp fun k : K₀ => leftRegular k f
  have hfinite : IsFiniteVector ρ f := by
    unfold IsFiniteVector
    rw [he]
    exact hf
  exact hfinite.map T

end CompactSubgroup

section RankOne

variable {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ) (hr : 0 < r)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne D.rationalInvolution)
local notation "Kc" => harrisNormOneCompact D C
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis

/-- The isotropic-line stabilizer in the signed norm-one group. -/
def harrisNormOneIsotropicLineStabilizer : Subgroup G₁ :=
  (harrisIsotropicLineStabilizer (d := C.distinguished) hr).comap
    ((chart).toMonoidHom.comp (normOne σ).subtype)

/-- The isotropic-line stabilizer and the norm-one compact subgroup
factor the full signed norm-one group in that order. -/
theorem surjective_harrisNormOneIsotropicLineStabilizer_mul_compact :
    Function.Surjective fun a : harrisNormOneIsotropicLineStabilizer D C hr × Kc =>
      (a.1 : G₁) * (a.2 : G₁) := by
  intro g
  obtain ⟨km, pm, hkm, hpm, hm⟩ := harrisRankOneCompactFactorization hr (chart g.val⁻¹)
  let k : G := (chart).symm km
  let p : G := (chart).symm pm
  have hk : chart k = km := (chart).apply_symm_apply _
  have hp : chart p = pm := (chart).apply_symm_apply _
  have he : g.val⁻¹ = k * p := by
    apply (chart).injective
    rw [show chart (k * p) = chart k * chart p from (chart).map_mul k p, hk, hp]
    exact hm
  have hk' : k ∈ D.archimedeanCentralizer C ∧ multiplier σ k = 1 := by
    obtain ⟨hcent, hmult⟩ := (mem_harrisCompactPart_iff km).mp hkm
    exact ⟨(D.realSimilitudesEquiv_mem_harrisKInfinity C k).mp (hk ▸ hcent),
      (C.realSimilitudesEquiv_multiplier D.totallyRealBasis k).symm.trans (hk ▸ hmult)⟩
  have hν : multiplier σ p = multiplier σ g.val⁻¹ := by
    rw [he, _root_.map_mul, hk'.2, one_mul]
  let k₁ : G₁ := ⟨k, by
    change (multiplier σ k) ^ 2 = 1
    rw [show multiplier σ k = 1 from hk'.2, one_pow]⟩
  let p₁ : G₁ := ⟨p, by
    change (multiplier σ p) ^ 2 = 1
    rw [show multiplier σ p = multiplier σ g.val⁻¹ from hν]
    exact (normOne σ).inv_mem g.property⟩
  have hk₁ : k₁ ∈ Kc := hk'.1
  have hp₁ : p₁ ∈ harrisNormOneIsotropicLineStabilizer D C hr := by
    change chart p ∈ harrisIsotropicLineStabilizer hr
    exact hp ▸ hpm
  refine ⟨⟨⟨p₁⁻¹, (harrisNormOneIsotropicLineStabilizer D C hr).inv_mem hp₁⟩,
    ⟨k₁⁻¹, (Kc).inv_mem hk₁⟩⟩, Subtype.ext ?_⟩
  change p⁻¹ * k⁻¹ = g.val
  rw [← mul_inv_rev, ← he, inv_inv]

end RankOne

end Langlands.Shimura.KottwitzReal
