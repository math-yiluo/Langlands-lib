import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeRepresenting

/-!
# Compact values of the opposite intertwiner

For a Harish-Chandra vector `x` of normalized induction from open-chamber Langlands data, fix
a basis `b` of the span of the `K`-orbit of `x` and, for each basis vector, a `K ∩ M`-finite
vector `r(b_i)` representing the scalar integrals `w ↦ ∫ ⟪w, F_{b_i}(n̄)⟫ dn̄`. The function
`f(k) = ∑ᵢ cᵢ(k) r(b_i)`, with `cᵢ(k)` the coordinates of `k⁻¹ · x`, is continuous on `K`,
takes `K ∩ M`-finite values, satisfies `⟪w, f(k)⟫ = ∫ ⟪w, F_x(k n̄)⟫ dn̄` for every
`K ∩ M`-finite `w`, and is covariant: `f(k c) = σ(c)⁻¹ f(k)` for `c ∈ K ∩ M`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TemperedOpposite

open MeasureTheory
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

section OrbitAction

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}

/-- The action of `K` on the span of the `K`-orbit of `x`. -/
def orbitAct (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (k : R.maximalCompact) : orbitSpan x →ₗ[ℂ] orbitSpan x :=
  (harishChandraKAction R (P.normalizedInduction σ ν).toFrechet k).restrict
    fun _ ha => action_mem_orbitSpan ha k

theorem coe_orbitAct (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (k : R.maximalCompact) (a : orbitSpan x) :
    ((orbitAct x k a : orbitSpan x) : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) =
      harishChandraKAction R _ k a :=
  rfl

theorem orbitAct_mul (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (k k' : R.maximalCompact) (a : orbitSpan x) :
    orbitAct x (k * k') a = orbitAct x k (orbitAct x k' a) := by
  apply Subtype.ext
  rw [coe_orbitAct, coe_orbitAct, coe_orbitAct, map_mul]
  rfl

theorem continuous_orbitAct_apply (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (a : orbitSpan x) : Continuous fun k : R.maximalCompact => orbitAct x k a := by
  have h := (continuous_action_maximalCompact R (P.normalizedInduction σ ν).toFrechet).comp
    (continuous_id.prodMk (continuous_const (y := a.1.1)))
  have h2 : Continuous fun k : R.maximalCompact =>
      harishChandraKAction R (P.normalizedInduction σ ν).toFrechet k
        (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :=
    h.subtype_mk fun k => (harishChandraKAction R _ k
      (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)).2
  exact h2.subtype_mk fun k => (orbitAct x k a).2

/-- The vector `k⁻¹ · x` of the orbit span. -/
def orbitVec (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (k : R.maximalCompact) : orbitSpan x :=
  orbitAct x k⁻¹ ⟨x, mem_orbitSpan_self x⟩

/-- The coordinates of `k⁻¹ · x` in the chosen basis of the orbit span. -/
def orbitCoeff (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (i : Fin (Module.finrank ℂ (orbitSpan x))) (k : R.maximalCompact) : ℂ :=
  (Module.finBasis ℂ (orbitSpan x)).repr (orbitVec x k) i

theorem continuous_coord_orbitAct
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (i : Fin (Module.finrank ℂ (orbitSpan x))) (a : orbitSpan x) :
    Continuous fun k : R.maximalCompact => (Module.finBasis ℂ (orbitSpan x)).repr
      (orbitAct x k a) i :=
  (((Module.finBasis ℂ (orbitSpan x)).coord i).continuous_of_finiteDimensional).comp
    (continuous_orbitAct_apply x a)

theorem continuous_orbitCoeff (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (i : Fin (Module.finrank ℂ (orbitSpan x))) : Continuous (orbitCoeff (P := P) x i) :=
  (continuous_coord_orbitAct x i _).comp continuous_inv

end OrbitAction

section CompactValue

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}
  (represent : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet →ₗ[ℂ]
    P.normalizedInductionSmooth σ ν)
  [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
  (μ : Measure (P.coverNbar (MonoidHom.id G)))
  {x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet}
  (r : orbitSpan x → σ.Space)

/-- The compact values `f(k) = ∑ᵢ cᵢ(k) r(b_i)`. -/
def compactValue (k : R.maximalCompact) : σ.Space :=
  ∑ i, orbitCoeff x i k • r (Module.finBasis ℂ (orbitSpan x) i)

omit [MeasurableSpace (P.coverNbar (MonoidHom.id G))] in
theorem continuous_compactValue : Continuous (compactValue r) :=
  continuous_finsetSum _ fun i _ => (continuous_orbitCoeff x i).smul continuous_const

omit [MeasurableSpace (P.coverNbar (MonoidHom.id G))] in
theorem compactValue_mem (hr : ∀ a, r a ∈ leviHC P σ) (k : R.maximalCompact) :
    compactValue r k ∈ leviHC P σ :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (hr _)

theorem scalarIntegral_eq_orbitVec
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    (k : R.maximalCompact) (w : σ.Space) :
    scalarIntegral represent μ x k w = scalarIntegral represent μ (orbitVec x k) 1 w := by
  rw [orbitVec, coe_orbitAct, scalarIntegral_action represent μ hK]
  simp

/-- **The defect formula.** For a vector `w` against which the scalar functions of the orbit
span are integrable, the defect `∫ ⟪w, F_x(k n̄)⟫ dn̄ - ⟪w, f(k)⟫` is the combination, with
coefficients `cᵢ(k)`, of the defects of the basis vectors. -/
theorem defect_eq_sum
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    {w : σ.Space}
    (hint : ∀ a ∈ orbitSpan x,
      Integrable (fun n : P.coverNbar (MonoidHom.id G) => ⟪w, (represent a).1 (1 * (n : G))⟫_ℂ)
        μ)
    (k : R.maximalCompact) :
    scalarIntegral represent μ x k w - ⟪w, compactValue r k⟫_ℂ =
      ∑ i, orbitCoeff x i k * (scalarIntegral represent μ (Module.finBasis ℂ (orbitSpan x) i) 1 w -
        ⟪w, r (Module.finBasis ℂ (orbitSpan x) i)⟫_ℂ) := by
  set b := Module.finBasis ℂ (orbitSpan x)
  have h1 : scalarIntegral represent μ x k w =
      ∑ i, orbitCoeff x i k * scalarIntegral represent μ (b i) 1 w := by
    rw [scalarIntegral_eq_orbitVec represent μ hK, ← scalarIntegralLinear_apply represent μ x 1 w
      hint, ← b.sum_repr (orbitVec x k), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, scalarIntegralLinear_apply, smul_eq_mul]
    rfl
  have h2 : ⟪w, compactValue r k⟫_ℂ = ∑ i, orbitCoeff x i k * ⟪w, r (b i)⟫_ℂ := by
    rw [compactValue, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  simp only [mul_sub]

variable [BorelSpace (P.coverNbar (MonoidHom.id G))] [μ.IsHaarMeasure]

/-- The compact values represent the scalar integrals against `K ∩ M`-finite vectors. -/
theorem inner_compactValue (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    (hB : OppositeRadicalXiMajorantStatement R)
    (hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < realPart P ν H)
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    (hr : ∀ a (w : σ.Space), w ∈ leviHC P σ → ⟪w, r a⟫_ℂ = scalarIntegral represent μ a 1 w)
    (k : R.maximalCompact) {w : σ.Space} (hw : w ∈ leviHC P σ) :
    ⟪w, compactValue r k⟫_ℂ = scalarIntegral represent μ x k w := by
  have h := defect_eq_sum represent μ r hK
    (integrable_of_mem represent μ hR hσ hB hν hK x (mem_leviFinite_of_mem hw) 1) k
  simp only [hr _ w hw, sub_self, mul_zero, Finset.sum_const_zero] at h
  exact (sub_eq_zero.1 h).symm

omit [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
  [BorelSpace (P.coverNbar (MonoidHom.id G))] in
/-- Two `K ∩ M`-finite vectors with the same inner products against all `K ∩ M`-finite
vectors are equal. -/
theorem eq_of_inner_leviHC {u u' : σ.Space} (hu : u ∈ leviHC P σ) (hu' : u' ∈ leviHC P σ)
    (h : ∀ w ∈ leviHC P σ, ⟪w, u⟫_ℂ = ⟪w, u'⟫_ℂ) : u = u' := by
  have hd := h (u - u') (sub_mem hu hu')
  rw [← sub_eq_zero, ← inner_sub_right, inner_self_eq_zero, sub_eq_zero] at hd
  exact hd

/-- **Covariance of the compact values** under `K ∩ M`. -/
theorem compactValue_mul (hA : OppositeRadicalConjugationStatement R) (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    (hB : OppositeRadicalXiMajorantStatement R)
    (hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < realPart P ν H)
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    (hr' : ∀ a, r a ∈ leviHC P σ)
    (hr : ∀ a (w : σ.Space), w ∈ leviHC P σ → ⟪w, r a⟫_ℂ = scalarIntegral represent μ a 1 w)
    (k : R.maximalCompact) (c : P.zeroLevi.maximalCompact) :
    compactValue r (k * toCompact c) = σ.action ((c : P.zeroLeviSubgroup))⁻¹ (compactValue r k) := by
  have hc : σ.action ((c : P.zeroLeviSubgroup))⁻¹ (compactValue r k) ∈ leviHC P σ :=
    action_mem_leviHC c⁻¹ (compactValue_mem r hr' k)
  refine eq_of_inner_leviHC (compactValue_mem r hr' _) hc fun w hw => ?_
  have hσu := isUnitary_of_tempered hσ
  rw [inner_compactValue represent μ r hR hσ hB hν hK hr _ hw, inner_action_inv hσu,
    inner_compactValue represent μ r hR hσ hB hν hK hr _ (action_mem_leviHC c hw),
    scalarIntegral, scalarIntegral, ← integral_inner_mul_zeroLevi hA hσu (represent x).2 μ]
  simp only [Subgroup.coe_mul, coe_toCompact]

end CompactValue

end Langlands.RealReductive.TemperedOpposite
