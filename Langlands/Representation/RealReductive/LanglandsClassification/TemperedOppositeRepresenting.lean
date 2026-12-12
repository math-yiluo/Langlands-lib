import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntegralBound
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeGeometry
import Langlands.Representation.RealReductive.LanglandsClassification.CompactFiniteFunctionals
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalXiMajorantStatement
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalConjugationStatement

/-!
# Representing vectors for the scalar opposite integrals

For a Harish-Chandra vector `x` of normalized induction from open-chamber Langlands data and
its smooth representative `F`, the values `F(k)` on `K` lie in a finite-dimensional space of
`K ∩ M`-finite vectors, the scalar integrals `∫ ⟪w, F(g n̄)⟫ dn̄` converge absolutely, and
for each `k ∈ K` the conjugate-linear functional `w ↦ ∫ ⟪w, F(k n̄)⟫ dn̄` on the
`K ∩ M`-finite vectors is represented by a `K ∩ M`-finite vector.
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

section Orbit

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}

/-- The span of the `K`-orbit of a Harish-Chandra vector of normalized induction. -/
def orbitSpan (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    Submodule ℂ (harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :=
  Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
    harishChandraKAction R (P.normalizedInduction σ ν).toFrechet k x)

theorem mem_orbitSpan_self (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    x ∈ orbitSpan x :=
  Submodule.subset_span ⟨1, by
    show harishChandraKAction R _ 1 x = x
    rw [map_one]
    rfl⟩

theorem action_mem_orbitSpan {x a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet}
    (ha : a ∈ orbitSpan x) (k : R.maximalCompact) :
    harishChandraKAction R (P.normalizedInduction σ ν).toFrechet k a ∈ orbitSpan x := by
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k', rfl⟩ := hy
    refine Submodule.subset_span ⟨k * k', ?_⟩
    show harishChandraKAction R _ (k * k') x =
      harishChandraKAction R _ k (harishChandraKAction R _ k' x)
    rw [map_mul]
    rfl
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

instance finiteDimensional_orbitSpan
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    FiniteDimensional ℂ (orbitSpan x) := by
  have hx := ((mem_harishChandraSpace_iff R _ _).1 x.2).1
  rw [Langlands.Archimedean.mem_kFiniteVectors_iff] at hx
  let f := (harishChandraSpace R (P.normalizedInduction σ ν).toFrechet).subtype
  have hmap : (orbitSpan x).map f = Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
      (P.normalizedInduction σ ν).toFrechet.linearRepresentation (k : G) x) := by
    rw [orbitSpan, Submodule.map_span, ← Set.range_comp]
    rfl
  have : FiniteDimensional ℂ ((orbitSpan x).map f) := by
    rw [hmap]
    exact hx
  exact LinearEquiv.finiteDimensional
    (Submodule.equivMapOfInjective f Subtype.val_injective (orbitSpan x)).symm

/-- Evaluation of a smooth vector at the identity. -/
def evalOne : P.normalizedInductionSmooth σ ν →ₗ[ℂ] σ.Space :=
  (LinearMap.proj (1 : G)).comp (P.normalizedInductionSmooth σ ν).subtype

theorem evalOne_apply (F : P.normalizedInductionSmooth σ ν) : evalOne F = F.1 1 :=
  rfl

/-- The values at the identity of the representatives of the orbit span. -/
def valueSpace
    (represent : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet →ₗ[ℂ]
      P.normalizedInductionSmooth σ ν)
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) : Submodule ℂ σ.Space :=
  (orbitSpan x).map (evalOne.comp represent)

instance finiteDimensional_valueSpace
    (represent : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet →ₗ[ℂ]
      P.normalizedInductionSmooth σ ν)
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    FiniteDimensional ℂ (valueSpace represent x) := by
  unfold valueSpace
  infer_instance

/-- An element of `K ∩ M` as an element of `K`. -/
def toCompact (c : P.zeroLevi.maximalCompact) : R.maximalCompact :=
  ⟨((c : P.zeroLeviSubgroup) : G), by
    have h : (c : P.zeroLeviSubgroup) ∈ R.maximalCompact.subgroupOf P.zeroLeviSubgroup :=
      P.zeroLevi_maximalCompact ▸ c.2
    exact h⟩

@[simp] theorem coe_toCompact (c : P.zeroLevi.maximalCompact) :
    ((toCompact c : R.maximalCompact) : G) = ((c : P.zeroLeviSubgroup) : G) :=
  rfl

theorem toCompact_inv (c : P.zeroLevi.maximalCompact) : toCompact c⁻¹ = (toCompact c)⁻¹ :=
  rfl

/-- Right translation by `M` on a smooth vector of normalized induction. -/
theorem apply_mul_zeroLevi {F : G → σ.Space} (hF : F ∈ P.normalizedInductionSmooth σ ν) (g : G)
    (m : P.zeroLeviSubgroup) : F (g * m) = σ.action m⁻¹ (F g) := by
  let s : P.inducingSubgroup := ⟨m, P.leviSubgroup_le_inducingSubgroup m.2.1⟩
  have h := P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν hF g s
  have hs : ((s⁻¹ : P.inducingSubgroup) : G) ∈ P.zeroLeviSubgroup := by
    change ((m : G))⁻¹ ∈ P.zeroLeviSubgroup
    exact P.zeroLeviSubgroup.inv_mem m.2
  rw [P.inducingRep_of_mem σ ν hs] at h
  exact h

variable (represent : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet →ₗ[ℂ]
  P.normalizedInductionSmooth σ ν)

theorem apply_compact_eq
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) (k : R.maximalCompact) :
    (represent a).1 k = (represent (harishChandraKAction R _ k⁻¹ a)).1 1 := by
  rw [hK, ParabolicPair.normalizedInductionTranslation_apply]
  simp

theorem apply_mem_valueSpace
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    {x a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet} (ha : a ∈ orbitSpan x)
    (k : R.maximalCompact) : (represent a).1 k ∈ valueSpace represent x := by
  rw [apply_compact_eq represent hK]
  exact Submodule.mem_map_of_mem (action_mem_orbitSpan ha k⁻¹)

theorem valueSpace_le_leviFinite
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    valueSpace represent x ≤ leviFinite P σ := by
  rintro _ ⟨a, ha, rfl⟩
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun c : P.zeroLevi.maximalCompact =>
    σ.action (c : P.zeroLeviSubgroup) ((represent a).1 1)))
  refine Submodule.finiteDimensional_of_le (S₂ := valueSpace represent x) ?_
  rw [Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  have h : σ.action (c : P.zeroLeviSubgroup) ((represent a).1 1) =
      (represent a).1 (toCompact c⁻¹ : G) := by
    have h' := apply_mul_zeroLevi (represent a).2 1 ((c⁻¹ : P.zeroLevi.maximalCompact) :
      P.zeroLeviSubgroup)
    rw [one_mul] at h'
    rw [coe_toCompact, h']
    simp
  change σ.action (c : P.zeroLeviSubgroup) ((represent a).1 1) ∈ valueSpace represent x
  rw [h]
  exact apply_mem_valueSpace represent hK ha _

end Orbit

section Integrability

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}

/-- The Harish-Chandra majorant is dominated along `N̄` by one integrable function, uniformly
for left translates by a compact set. -/
theorem exists_integrable_majorant [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
    [BorelSpace (P.coverNbar (MonoidHom.id G))] (hR : R.IsInnerType)
    (hB : OppositeRadicalXiMajorantStatement R) (d : P.zeroLevi.IwasawaCoordinates)
    {η : Module.Dual ℝ P.splitPart}
    (hη : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < η H)
    (μ : Measure (P.coverNbar (MonoidHom.id G))) [μ.IsHaarMeasure] {C : Set G}
    (hC : IsCompact C) :
    ∃ h : P.coverNbar (MonoidHom.id G) → ℝ, Integrable h μ ∧
      ∀ g ∈ C, ∀ n : P.coverNbar (MonoidHom.id G), majorant P d η (g * (n : G)) ≤ h n := by
  obtain rfl := BorelSpace.measurable_eq (α := P.coverNbar (MonoidHom.id G))
  exact hB hR P d η hη μ inferInstance C hC

variable (represent : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet →ₗ[ℂ]
  P.normalizedInductionSmooth σ ν)

/-- Uniform integrable domination of the scalar functions `n̄ ↦ ⟪w, F(g n̄)⟫` for `F` the
representative of a vector in the orbit span and `w` a `K ∩ M`-finite vector. -/
theorem exists_integrable_bound [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
    [BorelSpace (P.coverNbar (MonoidHom.id G))] (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    (hB : OppositeRadicalXiMajorantStatement R)
    (hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < realPart P ν H)
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    {x a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet} (ha : a ∈ orbitSpan x)
    {w : σ.Space} (hw : w ∈ leviFinite P σ)
    (μ : Measure (P.coverNbar (MonoidHom.id G))) [μ.IsHaarMeasure] {C : Set G}
    (hC : IsCompact C) :
    ∃ h : P.coverNbar (MonoidHom.id G) → ℝ, Integrable h μ ∧
      ∀ g ∈ C, ∀ n : P.coverNbar (MonoidHom.id G),
        ‖⟪w, (represent a).1 (g * (n : G))⟫_ℂ‖ ≤ h n := by
  obtain ⟨d⟩ := RealReductiveGroup.nonempty_iwasawaCoordinates P.zeroLevi
  obtain ⟨h, hint, hle⟩ := exists_integrable_majorant hR hB d hν μ hC
  obtain ⟨B, hB'⟩ := exists_norm_inner_le_majorant hR hσ d hw (valueSpace represent x)
    (valueSpace_le_leviFinite represent hK x) (represent a).2
    (fun k => apply_mem_valueSpace represent hK ha k)
  refine ⟨fun n => |B| * h n, hint.const_mul _, fun g hg n => ?_⟩
  have h0 : 0 ≤ majorant P d (realPart P ν) (g * (n : G)) :=
    (mul_pos (Real.exp_pos _) (RealReductiveGroup.sphericalXi_pos d _)).le
  calc ‖⟪w, (represent a).1 (g * (n : G))⟫_ℂ‖
      ≤ B * majorant P d (realPart P ν) (g * (n : G)) := hB' _
    _ ≤ |B| * majorant P d (realPart P ν) (g * (n : G)) :=
      mul_le_mul_of_nonneg_right (le_abs_self B) h0
    _ ≤ |B| * h n := mul_le_mul_of_nonneg_left (hle g hg n) (abs_nonneg B)

theorem continuous_inner_apply_mul {F : G → σ.Space} (hF : F ∈ P.normalizedInductionSmooth σ ν)
    (w : σ.Space) (g : G) :
    Continuous fun n : P.coverNbar (MonoidHom.id G) => ⟪w, F (g * (n : G))⟫_ℂ :=
  continuous_const.inner ((ParabolicPair.continuous_of_mem_normalizedInductionSmooth hF).comp
    (continuous_const.mul continuous_subtype_val))

theorem integrable_inner_apply_mul [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
    [BorelSpace (P.coverNbar (MonoidHom.id G))] (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    (hB : OppositeRadicalXiMajorantStatement R)
    (hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < realPart P ν H)
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    {x a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet} (ha : a ∈ orbitSpan x)
    {w : σ.Space} (hw : w ∈ leviFinite P σ)
    (μ : Measure (P.coverNbar (MonoidHom.id G))) [μ.IsHaarMeasure] (g : G) :
    Integrable (fun n : P.coverNbar (MonoidHom.id G) => ⟪w, (represent a).1 (g * (n : G))⟫_ℂ)
      μ := by
  obtain ⟨h, hint, hle⟩ := exists_integrable_bound represent hR hσ hB hν hK ha hw μ
    (isCompact_singleton (x := g))
  exact hint.mono' (continuous_inner_apply_mul (represent a).2 w g).aestronglyMeasurable
    (Filter.Eventually.of_forall fun n => hle g rfl n)

end Integrability

section Levi

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}

/-- An element of `M` as an element of the Levi subgroup `M A`. -/
def toLevi (m : P.zeroLeviSubgroup) : P.leviSubgroup :=
  ⟨m, m.2.1⟩

@[simp] theorem coe_toLevi (m : P.zeroLeviSubgroup) : ((toLevi m : P.leviSubgroup) : G) = m :=
  rfl

theorem splitCoord_toLevi (m : P.zeroLeviSubgroup) : P.splitCoord (toLevi m) = 0 :=
  P.splitCoord_of_mem m.2

theorem zeroLeviPart_toLevi (m : P.zeroLeviSubgroup) : P.zeroLeviPart (toLevi m) = m := by
  apply Subtype.ext
  rw [ParabolicPair.coe_zeroLeviPart, splitCoord_toLevi, P.splitPartExp_zero, inv_one, mul_one,
    coe_toLevi]

/-- Right translation by an element of `M`. -/
theorem inner_apply_mul_zeroLevi (hσ : σ.IsUnitary) {F : G → σ.Space}
    (hF : F ∈ P.normalizedInductionSmooth σ ν) (y : G) (m : P.zeroLeviSubgroup) (w : σ.Space) :
    ⟪w, F (y * m)⟫_ℂ = ⟪σ.action m w, F y⟫_ℂ := by
  have h := inner_apply_mul_levi hσ hF y (toLevi m) w
  simpa [splitCoord_toLevi, zeroLeviPart_toLevi] using h

/-- Conjugation by an element of `M` preserves Haar measure on `N̄`. -/
theorem exists_measurePreserving_conj [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
    [BorelSpace (P.coverNbar (MonoidHom.id G))] (hA : OppositeRadicalConjugationStatement R)
    (μ : Measure (P.coverNbar (MonoidHom.id G))) [μ.IsHaarMeasure] (m : P.zeroLeviSubgroup) :
    ∃ c : P.coverNbar (MonoidHom.id G) ≃ₜ P.coverNbar (MonoidHom.id G),
      (∀ n, (c n : G) = (m : G)⁻¹ * n * m) ∧ MeasurePreserving c μ μ := by
  obtain rfl := BorelSpace.measurable_eq (α := P.coverNbar (MonoidHom.id G))
  obtain ⟨c, hc, hmap⟩ := hA P μ inferInstance (toLevi m)
  let : MeasurableSpace (P.coverNbar (MonoidHom.id G)) := borel _
  have : BorelSpace (P.coverNbar (MonoidHom.id G)) := ⟨rfl⟩
  refine ⟨c, hc, c.continuous.measurable, ?_⟩
  rw [hmap, splitCoord_toLevi, map_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_smul]

/-- The scalar integral at `y m` is the integral at `y` against `σ(m) w`. -/
theorem integral_inner_mul_zeroLevi [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
    [BorelSpace (P.coverNbar (MonoidHom.id G))] (hA : OppositeRadicalConjugationStatement R)
    (hσ : σ.IsUnitary) {F : G → σ.Space} (hF : F ∈ P.normalizedInductionSmooth σ ν)
    (μ : Measure (P.coverNbar (MonoidHom.id G))) [μ.IsHaarMeasure] (m : P.zeroLeviSubgroup)
    (y : G) (w : σ.Space) :
    ∫ n, ⟪w, F (y * m * (n : G))⟫_ℂ ∂μ = ∫ n, ⟪σ.action m w, F (y * (n : G))⟫_ℂ ∂μ := by
  obtain ⟨c, hc, hmp⟩ := exists_measurePreserving_conj hA μ m
  have h : ∀ n, ⟪w, F (y * m * (c n : G))⟫_ℂ = ⟪σ.action m w, F (y * (n : G))⟫_ℂ := by
    intro n
    rw [hc, show y * (m : G) * ((m : G)⁻¹ * n * m) = y * n * m by group,
      inner_apply_mul_zeroLevi hσ hF]
  rw [← funext h]
  exact (hmp.integral_comp c.measurableEmbedding
    (fun n => ⟪w, F (y * m * (n : G))⟫_ℂ)).symm

/-- Integrability against `σ(m) z` follows from integrability at `g m` against `z`. -/
theorem integrable_inner_action_zeroLevi [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
    [BorelSpace (P.coverNbar (MonoidHom.id G))] (hA : OppositeRadicalConjugationStatement R)
    (hσ : σ.IsUnitary) {F : G → σ.Space} (hF : F ∈ P.normalizedInductionSmooth σ ν)
    (μ : Measure (P.coverNbar (MonoidHom.id G))) [μ.IsHaarMeasure] (m : P.zeroLeviSubgroup)
    (g : G) (z : σ.Space)
    (hint : Integrable (fun n : P.coverNbar (MonoidHom.id G) => ⟪z, F (g * m * (n : G))⟫_ℂ) μ) :
    Integrable (fun n : P.coverNbar (MonoidHom.id G) => ⟪σ.action m z, F (g * (n : G))⟫_ℂ)
      μ := by
  obtain ⟨c, hc, hmp⟩ := exists_measurePreserving_conj hA μ m
  have h : ∀ n, ⟪z, F (g * m * (c n : G))⟫_ℂ = ⟪σ.action m z, F (g * (n : G))⟫_ℂ := by
    intro n
    rw [hc, show g * (m : G) * ((m : G)⁻¹ * n * m) = g * n * m by group,
      inner_apply_mul_zeroLevi hσ hF]
  rw [← funext h]
  exact (hmp.integrable_comp_emb c.measurableEmbedding).2 hint

end Levi

section Representing

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}
  (represent : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet →ₗ[ℂ]
    P.normalizedInductionSmooth σ ν)

/-- The Harish-Chandra space of `σ` for `K ∩ M`, as a subspace of `σ.Space`. -/
def leviHC (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) :
    Submodule ℂ σ.Space :=
  harishChandraSpace P.zeroLevi σ.toFrechet

theorem mem_leviFinite_of_mem {w : σ.Space} (hw : w ∈ leviHC P σ) : w ∈ leviFinite P σ :=
  hw.1

theorem action_mem_leviHC (c : P.zeroLevi.maximalCompact) {w : σ.Space} (hw : w ∈ leviHC P σ) :
    σ.action (c : P.zeroLeviSubgroup) w ∈ leviHC P σ :=
  (harishChandraKAction P.zeroLevi σ.toFrechet c ⟨w, hw⟩).2

theorem represent_action_apply
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (g : G) : (represent (harishChandraKAction R _ k a)).1 g = (represent a).1 ((k : G)⁻¹ * g) := by
  rw [hK, ParabolicPair.normalizedInductionTranslation_apply]

variable [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
  (μ : Measure (P.coverNbar (MonoidHom.id G)))

/-- The scalar integral `∫ ⟪w, F_a(g n̄)⟫ dn̄` for the representative `F_a` of `a`. -/
def scalarIntegral (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) (g : G)
    (w : σ.Space) : ℂ :=
  ∫ n, ⟪w, (represent a).1 (g * (n : G))⟫_ℂ ∂μ

theorem scalarIntegral_action
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (g : G) (w : σ.Space) :
    scalarIntegral represent μ (harishChandraKAction R _ k a) g w =
      scalarIntegral represent μ a ((k : G)⁻¹ * g) w := by
  simp only [scalarIntegral, represent_action_apply represent hK, mul_assoc]

/-- For a vector `w` against which the scalar functions of the orbit span are integrable, the
scalar integral is linear on the orbit span. -/
def scalarIntegralLinear (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (g : G) (w : σ.Space)
    (hint : ∀ a ∈ orbitSpan x,
      Integrable (fun n : P.coverNbar (MonoidHom.id G) => ⟪w, (represent a).1 (g * (n : G))⟫_ℂ)
        μ) :
    orbitSpan x →ₗ[ℂ] ℂ where
  toFun a := scalarIntegral represent μ a g w
  map_add' a a' := by
    simp only [scalarIntegral, Submodule.coe_add, map_add, Pi.add_apply, inner_add_right]
    exact integral_add (hint a a.2) (hint a' a'.2)
  map_smul' t a := by
    simp only [scalarIntegral, Submodule.coe_smul, map_smul, Pi.smul_apply, inner_smul_right,
      integral_const_mul, RingHom.id_apply, smul_eq_mul]

theorem scalarIntegralLinear_apply (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (g : G) (w : σ.Space)
    (hint : ∀ a ∈ orbitSpan x,
      Integrable (fun n : P.coverNbar (MonoidHom.id G) => ⟪w, (represent a).1 (g * (n : G))⟫_ℂ)
        μ) (a : orbitSpan x) :
    scalarIntegralLinear represent μ x g w hint a = scalarIntegral represent μ a g w :=
  rfl

variable [BorelSpace (P.coverNbar (MonoidHom.id G))] [μ.IsHaarMeasure]

theorem integrable_of_mem (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    (hB : OppositeRadicalXiMajorantStatement R)
    (hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < realPart P ν H)
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) {w : σ.Space}
    (hw : w ∈ leviFinite P σ) (g : G) :
    ∀ a ∈ orbitSpan x,
      Integrable (fun n : P.coverNbar (MonoidHom.id G) => ⟪w, (represent a).1 (g * (n : G))⟫_ℂ)
        μ :=
  fun _ ha => integrable_inner_apply_mul represent hR hσ hB hν hK ha hw μ g

/-- The functional `w ↦ conj (∫ ⟪w, F_a(n̄)⟫ dn̄)` on the `K ∩ M`-finite vectors. -/
def functional (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    (hB : OppositeRadicalXiMajorantStatement R)
    (hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < realPart P ν H)
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    {x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet} (a : orbitSpan x) :
    leviHC P σ →ₗ[ℂ] ℂ where
  toFun w := starRingEnd ℂ (scalarIntegral represent μ a 1 w.1)
  map_add' w w' := by
    simp only [scalarIntegral, Submodule.coe_add, inner_add_left]
    rw [integral_add (integrable_inner_apply_mul represent hR hσ hB hν hK a.2
      (mem_leviFinite_of_mem w.2) μ 1) (integrable_inner_apply_mul represent hR hσ hB hν hK a.2
      (mem_leviFinite_of_mem w'.2) μ 1), map_add]
  map_smul' t w := by
    simp only [scalarIntegral, Submodule.coe_smul, inner_smul_left, integral_const_mul, map_mul,
      Complex.conj_conj, RingHom.id_apply, smul_eq_mul]

theorem functional_apply (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    (hB : OppositeRadicalXiMajorantStatement R)
    (hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < realPart P ν H)
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    {x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet} (a : orbitSpan x)
    (w : leviHC P σ) :
    functional represent μ hR hσ hB hν hK a w =
      starRingEnd ℂ (scalarIntegral represent μ a 1 w.1) :=
  rfl

/-- The common kernel of the functionals of the orbit span. -/
def commonKernel (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    (hB : OppositeRadicalXiMajorantStatement R)
    (hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < realPart P ν H)
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    Submodule ℂ (leviHC P σ) :=
  ⨅ a : orbitSpan x, LinearMap.ker (functional represent μ hR hσ hB hν hK a)

theorem commonKernel_action (hA : OppositeRadicalConjugationStatement R) (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    (hB : OppositeRadicalXiMajorantStatement R)
    (hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < realPart P ν H)
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (c : P.zeroLevi.maximalCompact) (w : leviHC P σ)
    (hw : w ∈ commonKernel represent μ hR hσ hB hν hK x) :
    (⟨σ.action (c : P.zeroLeviSubgroup) w, action_mem_leviHC c w.2⟩ : leviHC P σ) ∈
      commonKernel represent μ hR hσ hB hν hK x := by
  simp only [commonKernel, Submodule.mem_iInf, LinearMap.mem_ker] at hw ⊢
  intro a
  have h := hw ⟨harishChandraKAction R _ (toCompact c⁻¹) a, action_mem_orbitSpan a.2 _⟩
  have key : scalarIntegral represent μ a 1 (σ.action (c : P.zeroLeviSubgroup) w.1) =
      scalarIntegral represent μ (harishChandraKAction R _ (toCompact c⁻¹) a) 1 w.1 := by
    rw [scalarIntegral_action represent μ hK]
    have hcc : ((toCompact c⁻¹ : R.maximalCompact) : G)⁻¹ * 1 =
        1 * ((c : P.zeroLeviSubgroup) : G) := by
      simp [coe_toCompact]
    rw [hcc, scalarIntegral, scalarIntegral,
      integral_inner_mul_zeroLevi hA (isUnitary_of_tempered hσ) (represent a).2 μ]
  rw [functional_apply, key]
  exact h

theorem finiteDimensional_quotient_commonKernel (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    (hB : OppositeRadicalXiMajorantStatement R)
    (hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < realPart P ν H)
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    FiniteDimensional ℂ (leviHC P σ ⧸
      commonKernel represent μ hR hσ hB hν hK x) := by
  let b := Module.finBasis ℂ (orbitSpan x)
  let Ψ : leviHC P σ →ₗ[ℂ]
      (Fin (Module.finrank ℂ (orbitSpan x)) → ℂ) :=
    LinearMap.pi fun i => functional represent μ hR hσ hB hν hK (b i)
  have hle : LinearMap.ker Ψ ≤ commonKernel represent μ hR hσ hB hν hK x := by
    intro w hw
    simp only [commonKernel, Submodule.mem_iInf, LinearMap.mem_ker]
    intro a
    have hzero : scalarIntegralLinear represent μ x 1 w.1
        (integrable_of_mem represent μ hR hσ hB hν hK x (mem_leviFinite_of_mem w.2) 1) = 0 := by
      refine b.ext fun i => ?_
      have hi := congrFun (LinearMap.mem_ker.1 hw) i
      simp only [Ψ, LinearMap.pi_apply, functional_apply, Pi.zero_apply, map_eq_zero] at hi
      rw [scalarIntegralLinear_apply, hi, LinearMap.zero_apply]
    have ha := LinearMap.congr_fun hzero a
    rw [scalarIntegralLinear_apply, LinearMap.zero_apply] at ha
    rw [functional_apply, ha, map_zero]
  have : FiniteDimensional ℂ (leviHC P σ ⧸ LinearMap.ker Ψ) :=
    LinearEquiv.finiteDimensional Ψ.quotKerEquivRange.symm
  exact Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)

/-- **Representing vectors.** For each vector `a` of the orbit span, the integrals
`∫ ⟪w, F_a(n̄)⟫ dn̄` over the `K ∩ M`-finite vectors `w` are inner products with one
`K ∩ M`-finite vector. -/
theorem exists_representing (hA : OppositeRadicalConjugationStatement R) (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    (hB : OppositeRadicalXiMajorantStatement R)
    (hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < realPart P ν H)
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))
    {x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet} (a : orbitSpan x) :
    ∃ y : σ.Space, y ∈ leviHC P σ ∧
      ∀ w : σ.Space, w ∈ leviHC P σ →
        ⟪w, y⟫_ℂ = scalarIntegral represent μ a 1 w := by
  have hU := isUnitary_of_tempered hσ
  obtain ⟨y, hy⟩ := compactFiniteFunctionals (R := P.zeroLevi) σ
    (isAdmissibleLC_of_tempered hR hσ) (fun k x y => hU k x y)
    (commonKernel represent μ hR hσ hB hν hK x)
    (fun c w hw => commonKernel_action represent μ hA hR hσ hB hν hK x c ⟨w.1, w.2⟩ hw)
    (finiteDimensional_quotient_commonKernel represent μ hR hσ hB hν hK x)
    (functional represent μ hR hσ hB hν hK a)
    (iInf_le (fun a : orbitSpan x => LinearMap.ker (functional represent μ hR hσ hB hν hK a)) a)
  refine ⟨y.1, y.2, fun w hw => ?_⟩
  have h : starRingEnd ℂ ⟪w, y.1⟫_ℂ = starRingEnd ℂ (scalarIntegral represent μ a 1 w) := by
    rw [inner_conj_symm]
    exact hy ⟨w, hw⟩
  exact (starRingEnd ℂ).injective h

end Representing

end Langlands.RealReductive.TemperedOpposite
