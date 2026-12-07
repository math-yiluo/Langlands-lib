import Langlands.Automorphic.GeneralLinearBlockCompactSlices
import Langlands.Global.AdelicBlockScalarSections
import Langlands.Global.AdelicGLIwasawa
import Langlands.Representation.Archimedean.RealInductionStagesFamily

/-! # Levi slices of compact averages of sections of a cuspidal datum

Let `φ` be a section of a cuspidal datum of `GL_n` and let
`Θ g = ∫ ω(g, κ) φ(g κ a) dκ` be an average over the archimedean standard compact subgroup,
with a weight `ω` that is left invariant under the block parabolic. If `Θ` is continuous and
right finite under the standard maximal compact subgroup, then `Θ` is left invariant under the
unipotent radical and its normalized Levi slices lie in the span of products of block
coefficients. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  Langlands.Automorphic.GroupSchemeFunctions Langlands.CompactRepresentativeWeights
  Langlands.CompactProductWeights GeneralLinearGroupPoints
  Langlands.Global.AdelicBlockParabolic Langlands.Global.AdelicBlockDeterminantCharacter
  Langlands.Global.PrimitiveAdelicHeight Langlands.Global.AdelicBlockScalarSections
  Langlands.Automorphic.CuspidalFixedSmoothDensity

attribute [local instance] blockCompactMeasurableSpace blockCompactBorelSpace
  blockCompactSecondCountable

private local instance (F : Type) [Field F] [NumberField F] (s : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F s) :=
  Submodule.addCommGroup _

private local instance (F : Type) [Field F] [NumberField F] (s : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F s) :=
  Submodule.addCommGroup _

private local instance (F : Type) [Field F] [NumberField F] (s : ℕ) :
    AddCommGroup (AutomorphicForms F s) :=
  Submodule.addCommGroup _

private local instance (F : Type) [Field F] [NumberField F] (s : ℕ) :
    AddCommGroup (StableAutomorphicFunctions F s) :=
  Submodule.addCommGroup _

private local instance (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    (r : ℕ) (S : CuspidalOperatorRealization F r) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

local notation "μK" s => Langlands.Analysis.compactProbabilityHaar (standardInfiniteCompact _ s)

section General

variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : Langlands.GeneralLinear.BlockShape n)

theorem continuous_leviEmbedding_adeles : Continuous (B.leviEmbedding (Adeles F)) :=
  (B.leviEmbeddingContinuous (Adeles F)).continuous

/-- The normalized Levi slices of a function that is right finite under the standard maximal
compact subgroup span a finite-dimensional space. -/
theorem finiteDimensional_span_normalizedSlice (f : AdelicGL F n → ℂ)
    (hf : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : standardCompact F n => fun g => f (g * k.val)))) :
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : standardCompact F n => normalizedSlice F B f k)) := by
  let Λ : (AdelicGL F n → ℂ) →ₗ[ℂ] (FullLevi F B → ℂ) :=
    { toFun := fun h m => (leviHalfCharacter F B m : ℂ)⁻¹ * h (B.leviEmbedding (Adeles F) m)
      map_add' := fun h₁ h₂ => funext fun m => mul_add _ _ _
      map_smul' := fun c h => funext fun m => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hle : Submodule.span ℂ (Set.range fun k : standardCompact F n => normalizedSlice F B f k) ≤
      (Submodule.span ℂ (Set.range fun k : standardCompact F n => fun g => f (g * k.val))).map Λ := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

/-- A function left invariant under the unipotent radical, evaluated at a Levi point times a
parabolic point times a compact point: the normalized value is the positive half of the
parabolic point times the normalized slice at the compact point, read at the product of the Levi
point and the Levi part of the parabolic point. -/
theorem leviHalfCharacter_inv_mul_apply (f : AdelicGL F n → ℂ)
    (hN : ∀ (u : B.unipotentRadical (Adeles F)) (g : AdelicGL F n), f (u.val.val * g) = f g)
    (m : FullLevi F B) (p : Full F B) (q : standardCompact F n) :
    (leviHalfCharacter F B m : ℂ)⁻¹ * f (B.leviEmbedding (Adeles F) m * (p.val * q.val)) =
      (parabolicHalfCharacter F B p : ℂ) *
        normalizedSlice F B f q (m * B.leviProjection (Adeles F) p) := by
  let fS : ScalarSections F B ⊤ := ⟨f, hN, fun _ => Submodule.mem_top⟩
  have h := scalarSection_apply_mul F B ⊤ fS (B.leviInParabolic (Adeles F) m * p) q
  have harg : B.leviEmbedding (Adeles F) m * (p.val * q.val) =
      (B.leviInParabolic (Adeles F) m * p).val * q.val := by
    rw [← mul_assoc]
    rfl
  have hm : (leviHalfCharacter F B m : ℂ) ≠ 0 := Units.ne_zero _
  rw [harg]
  change (leviHalfCharacter F B m : ℂ)⁻¹ * fS.val _ = _
  rw [h, map_mul, map_mul, parabolicHalfCharacter_section, B.leviProjection_section (Adeles F),
    Units.val_mul,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]

/-- Iwasawa decomposition with a prescribed finite parabolic part: if the finite part of `g` is
`b₀ q_f` with `q_f` integral, then `g = p q` with `p` in the parabolic with finite part `b₀` and
`q` in the standard maximal compact subgroup. -/
theorem exists_parabolic_compact_of_finite (b₀ : Finite F B) (qf : FiniteAdelicGL F n)
    (hqf : qf ∈ FiniteAdelicGL.standardIntegral F n) (g : AdelicGL F n)
    (hg : AdelicGL.finite F n g = b₀.val * qf) :
    ∃ (p : Infinite F B) (q : standardCompact F n), g = (pair F B p b₀).val * q.val := by
  obtain ⟨β, κ, h, hβ, hκ⟩ := exists_infinite_iwasawa F n (AdelicGL.infinite F n g)
  refine ⟨⟨β, B.mem_parabolic_of_isUpperTriangular β hβ⟩, ⟨AdelicGL.pair F n κ qf, ?_⟩, ?_⟩
  · rw [mem_standardCompact_iff, AdelicGL.infinite_pair, AdelicGL.finite_pair]
    exact ⟨hκ, hqf⟩
  · apply AdelicGL.ext_infinite_finite F n
    · rw [map_mul, pair_val, AdelicGL.infinite_pair, AdelicGL.infinite_pair]
      exact h
    · rw [map_mul, pair_val, AdelicGL.finite_pair, AdelicGL.finite_pair]
      exact hg

end General

section Averages

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {n k : ℕ}
  (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = n) (S : ∀ j, CuspidalOperatorRealization F (d j))

local notation "B" => cuspidalDatumShape d hd

/-- The average `g ↦ ∫ ω(g, κ) φ(g κ a) dκ` over the archimedean standard compact subgroup. -/
def compactAveragedSection (ω : AdelicGL F n → standardInfiniteCompact F n → ℂ)
    (φ : AdelicGL F n → ℂ) (a : AdelicGL F n) (g : AdelicGL F n) : ℂ :=
  ∫ κ, ω g κ * φ (g * AdelicGL.ofInfinite F n κ.val * a) ∂(μK n)

omit [CompactSpace (AdeleQuotient F)] in
/-- Right translation of a normalized slice by a block compact point. -/
theorem normalizedSlice_mul_blockCompactLevi (f : AdelicGL F n → ℂ) (q : standardCompact F n)
    (x : ∀ j, standardInfiniteCompact F (d j + 1)) (m : FullLevi F B) :
    normalizedSlice F B f q (m * blockCompactLevi F d hd x) =
      (leviHalfCharacter F B m : ℂ)⁻¹ * f ((B).leviEmbedding (Adeles F) m *
        ((B).leviEmbedding (Adeles F) (blockCompactLevi F d hd x) * q.val)) := by
  change (leviHalfCharacter F B (m * blockCompactLevi F d hd x) : ℂ)⁻¹ *
    f ((B).leviEmbedding (Adeles F) (m * blockCompactLevi F d hd x) * q.val) = _
  rw [map_mul, map_mul, leviHalfCharacter_blockCompactLevi, mul_one, mul_assoc]

/-- **Levi slices of compact averages of sections.** Let the realizations `S j` be trivial on
the split centres, `φ` a continuous section of the cuspidal datum, `a` an adelic point and `ω` a
weight on `GL_n(𝔸) × K∞`, integrable in the compact variable and left invariant under the block
parabolic in the first variable. If the average `Θ g = ∫ ω(g, κ) φ(g κ a) dκ` is continuous and
right finite under the standard maximal compact subgroup, then `Θ` is left invariant under the
unipotent radical and all its normalized Levi slices at standard compact points lie in the span
of products of block coefficients. -/
def CompactAveragedSectionSlicesStatement : Prop :=
  (∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) →
  ∀ (φ : AdelicGL F n → ℂ) (ω : AdelicGL F n → standardInfiniteCompact F n → ℂ)
    (a : AdelicGL F n),
    IsCuspidalDatumSection d hd S φ → Continuous φ →
    (∀ g, Integrable (ω g) (μK n)) →
    (∀ p ∈ (cuspidalDatumShape d hd).parabolic (Adeles F), ∀ g κ, ω (p * g) κ = ω g κ) →
    Continuous (compactAveragedSection F ω φ a) →
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun q : standardCompact F n =>
      fun g => compactAveragedSection F ω φ a (g * q.val))) →
    (∀ (u : (cuspidalDatumShape d hd).unipotentSubgroup (Adeles F)) (g : AdelicGL F n),
      compactAveragedSection F ω φ a (u.val * g) = compactAveragedSection F ω φ a g) ∧
    ∀ q : standardCompact F n,
      normalizedSlice F (cuspidalDatumShape d hd) (compactAveragedSection F ω φ a) q ∈
        blockCoefficientSpan F d hd S

set_option maxHeartbeats 2000000 in
theorem compactAveragedSectionSlices : CompactAveragedSectionSlicesStatement F d hd S := by
  classical
  intro hS φ ω a hφ hφc hω hωP hΘc hΘK
  have hN : ∀ (u : (B).unipotentRadical (Adeles F)) (g : AdelicGL F n),
      φ (u.val.val * g) = φ g := fun u g =>
    hφ.2.2.2.1 ⟨u.val.val, Subgroup.mem_map.mpr ⟨u.val, u.property, rfl⟩⟩ g
  refine ⟨fun u g => ?_, fun q₀ => ?_⟩
  · -- left invariance under the unipotent radical
    have hu : u.val ∈ (B).parabolic (Adeles F) := by
      obtain ⟨v, -, hv⟩ := Subgroup.mem_map.mp u.property
      rw [← hv]
      exact v.property
    refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
    have h1 : u.val * g * AdelicGL.ofInfinite F n κ.val * a =
        u.val * (g * AdelicGL.ofInfinite F n κ.val * a) := by
      simp only [mul_assoc]
    change ω (u.val * g) κ * φ (u.val * g * AdelicGL.ofInfinite F n κ.val * a) =
      ω g κ * φ (g * AdelicGL.ofInfinite F n κ.val * a)
    rw [hωP u.val hu g κ, h1, hφ.2.2.2.1 u]
  -- the space of slices of the average and its stability
  let Θ := compactAveragedSection F ω φ a
  let 𝒱 : Submodule ℂ (FullLevi F B → ℂ) :=
    Submodule.span ℂ (Set.range fun q : standardCompact F n => normalizedSlice F B Θ q)
  have h𝒱fin : FiniteDimensional ℂ 𝒱 := finiteDimensional_span_normalizedSlice F B Θ hΘK
  have hstable : ∀ s ∈ 𝒱, ∀ x, (fun m => s (m * blockCompactLevi F d hd x)) ∈ 𝒱 := by
    intro s hs x
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨q, rfl⟩ := hs
      refine Submodule.subset_span
        ⟨⟨_, mul_mem (leviEmbedding_blockCompactLevi_mem F d hd x) q.property⟩, ?_⟩
      funext m
      exact (normalizedSlice_mul_blockCompactLevi F d hd Θ q x m).symm
    | zero => exact Submodule.zero_mem _
    | add s₁ s₂ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    | smul c s _ h => exact Submodule.smul_mem _ c h
  have hcont : ∀ s ∈ 𝒱, ∀ m, Continuous fun x => s (m * blockCompactLevi F d hd x) := by
    intro s hs m
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨q, rfl⟩ := hs
      have heq : (fun x => normalizedSlice F B Θ q (m * blockCompactLevi F d hd x)) =
          fun x => (leviHalfCharacter F B m : ℂ)⁻¹ * Θ ((B).leviEmbedding (Adeles F) m *
            ((B).leviEmbedding (Adeles F) (blockCompactLevi F d hd x) * q.val)) :=
        funext fun x => normalizedSlice_mul_blockCompactLevi F d hd Θ q x m
      rw [heq]
      exact continuous_const.mul (hΘc.comp (continuous_const.mul
        (((continuous_leviEmbedding_adeles F B).comp
          (continuous_blockCompactLevi F d hd)).mul continuous_const)))
    | zero => exact continuous_const
    | add s₁ s₂ _ _ h₁ h₂ => exact h₁.add h₂
    | smul c s _ h => exact h.const_smul c
  -- one product weight reproduces the slices
  have hD : ∀ j, Dense ((finiteWeights :
      StarSubalgebra ℂ C(standardInfiniteCompact F (d j + 1), ℂ)) :
        Set C(standardInfiniteCompact F (d j + 1), ℂ)) := fun j =>
    dense_finiteWeights (compactComplexRepresentation F _)
      continuous_compactComplexRepresentation_orbit compactComplexRepresentation_injective
  obtain ⟨β, hβ, hrep⟩ := productWeightFiniteIdentity (fun j => μK (d j + 1))
    (fun j => ((finiteWeights : StarSubalgebra ℂ C(standardInfiniteCompact F (d j + 1), ℂ)) :
      Set C(standardInfiniteCompact F (d j + 1), ℂ))) 1
    (fun m x => m * blockCompactLevi F d hd x) 𝒱 (fun _ => inferInstance)
    (fun _ => inferInstance) hD (fun m => by simp) h𝒱fin hstable hcont
  -- finitely many block vectors carry the slices of `φ`
  have hφfin := finiteDimensional_span_normalizedSlice F B φ hφ.2.2.1
  obtain ⟨Z, hZ⟩ := exists_finset_le_span_blockCoefficientProduct F d hd S
    (Submodule.span ℂ (Set.range fun q : standardCompact F n => normalizedSlice F B φ q))
    (Submodule.span_le.mpr (by
      rintro _ ⟨q, rfl⟩
      exact hφ.2.2.2.2 q))
  -- the finite Iwasawa part of `q₀ a`
  obtain ⟨βf, κf, hfdec, hβf, hκf⟩ := exists_finite_iwasawa F n (AdelicGL.finite F n (q₀.val * a))
  let b₀ : Finite F B := ⟨βf, (B).mem_parabolic_of_isUpperTriangular βf hβf⟩
  obtain ⟨T, hTfin, hTS, hT⟩ := exists_blockCompactAverage_span F d hd S hS Z
    ((B).leviProjection (FiniteAdeles F) b₀) β hβ
  have hdec : ∀ κ : standardInfiniteCompact F n, ∃ (p : Infinite F B) (q : standardCompact F n),
      q₀.val * AdelicGL.ofInfinite F n κ.val * a = (pair F B p b₀).val * q.val := by
    intro κ
    refine exists_parabolic_compact_of_finite F B b₀ κf hκf _ ?_
    rw [map_mul, map_mul, AdelicGL.finite_ofInfinite, mul_one, ← map_mul, hfdec]
  choose pInf q hpq using hdec
  -- the integrand on the product of the block compacts and the compact
  let H : FullLevi F B → (∀ j, standardInfiniteCompact F (d j + 1)) →
      standardInfiniteCompact F n → ℂ := fun m x κ =>
    β x * ((leviHalfCharacter F B m : ℂ)⁻¹ * (ω q₀.val κ *
      φ ((B).leviEmbedding (Adeles F) (m * blockCompactLevi F d hd x) * q₀.val *
        AdelicGL.ofInfinite F n κ.val * a)))
  let w : standardInfiniteCompact F n → FullLevi F B → ℂ := fun κ m =>
    ∫ x, H m x κ ∂Measure.pi fun j => μK (d j + 1)
  have hHint : ∀ m, Integrable (Function.uncurry (H m))
      ((Measure.pi fun j => μK (d j + 1)).prod (μK n)) := by
    intro m
    let C : (∀ j, standardInfiniteCompact F (d j + 1)) × standardInfiniteCompact F n → ℂ :=
      fun z => β z.1 * ((leviHalfCharacter F B m : ℂ)⁻¹ *
        φ ((B).leviEmbedding (Adeles F) (m * blockCompactLevi F d hd z.1) * q₀.val *
          AdelicGL.ofInfinite F n z.2.val * a))
    have harg : Continuous fun z : (∀ j, standardInfiniteCompact F (d j + 1)) ×
        standardInfiniteCompact F n =>
        (B).leviEmbedding (Adeles F) (m * blockCompactLevi F d hd z.1) * q₀.val *
          AdelicGL.ofInfinite F n z.2.val * a := by
      have h1 : Continuous fun z : (∀ j, standardInfiniteCompact F (d j + 1)) ×
          standardInfiniteCompact F n =>
          (B).leviEmbedding (Adeles F) (m * blockCompactLevi F d hd z.1) :=
        (continuous_leviEmbedding_adeles F B).comp
          (continuous_const.mul ((continuous_blockCompactLevi F d hd).comp continuous_fst))
      have h2 : Continuous fun z : (∀ j, standardInfiniteCompact F (d j + 1)) ×
          standardInfiniteCompact F n => AdelicGL.ofInfinite F n z.2.val :=
        (AdelicGL.ofInfinite F n).continuous.comp (continuous_subtype_val.comp continuous_snd)
      exact ((h1.mul continuous_const).mul h2).mul continuous_const
    have hC : Continuous C :=
      (β.continuous.comp continuous_fst).mul (continuous_const.mul (hφc.comp harg))
    let Cc : C((∀ j, standardInfiniteCompact F (d j + 1)) × standardInfiniteCompact F n, ℂ) :=
      ⟨C, hC⟩
    have : OpensMeasurableSpace (∀ j, standardInfiniteCompact F (d j + 1)) := inferInstance
    have : SecondCountableTopology (∀ j, standardInfiniteCompact F (d j + 1)) := inferInstance
    have : SecondCountableTopologyEither (∀ j, standardInfiniteCompact F (d j + 1))
        (standardInfiniteCompact F n) :=
      secondCountableTopologyEither_of_left _ _
    have : OpensMeasurableSpace ((∀ j, standardInfiniteCompact F (d j + 1)) ×
        standardInfiniteCompact F n) := Prod.opensMeasurableSpace
    have hint := ((hω q₀.val).comp_snd (Measure.pi fun j => μK (d j + 1))).bdd_mul
      hC.aestronglyMeasurable (c := ‖Cc‖)
      (Filter.Eventually.of_forall fun z => Cc.norm_coe_le_norm z)
    refine hint.congr (Filter.Eventually.of_forall fun z => ?_)
    change C z * ω q₀.val z.2 = H m z.1 z.2
    simp only [C, H]
    ring
  have hwint : ∀ m, Integrable (fun κ => w κ m) (μK n) := fun m =>
    (hHint m).integral_prod_right
  -- each `w κ` is a combination of averages of slices of `φ`
  have hwT : ∀ κ, w κ ∈ T := by
    intro κ
    have hw : w κ = (ω q₀.val κ * (parabolicHalfCharacter F B (pair F B (pInf κ) b₀) : ℂ)) •
        blockCompactAverage F d hd β (normalizedSlice F B φ (q κ))
          (leviPair F B ((B).leviProjection (InfiniteAdeles F) (pInf κ))
            ((B).leviProjection (FiniteAdeles F) b₀)) := by
      funext m
      change ∫ x, H m x κ ∂Measure.pi (fun j => μK (d j + 1)) =
        (ω q₀.val κ * (parabolicHalfCharacter F B (pair F B (pInf κ) b₀) : ℂ)) *
          ∫ x, β x * normalizedSlice F B φ (q κ) (m * blockCompactLevi F d hd x *
            leviPair F B ((B).leviProjection (InfiniteAdeles F) (pInf κ))
              ((B).leviProjection (FiniteAdeles F) b₀)) ∂Measure.pi (fun j => μK (d j + 1))
      refine Eq.trans ?_ (integral_const_mul _ _)
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have h1 : (B).leviEmbedding (Adeles F) (m * blockCompactLevi F d hd x) * q₀.val *
          AdelicGL.ofInfinite F n κ.val * a = (B).leviEmbedding (Adeles F)
            (m * blockCompactLevi F d hd x) * ((pair F B (pInf κ) b₀).val * (q κ).val) := by
        rw [← hpq κ]
        simp only [mul_assoc]
      have h2 := leviHalfCharacter_inv_mul_apply F B φ hN (m * blockCompactLevi F d hd x)
        (pair F B (pInf κ) b₀) (q κ)
      have h3 : (leviHalfCharacter F B (m * blockCompactLevi F d hd x) : ℂ) =
          leviHalfCharacter F B m := by
        rw [map_mul, leviHalfCharacter_blockCompactLevi, mul_one]
      rw [h3, leviProjection_pair] at h2
      change β x * ((leviHalfCharacter F B m : ℂ)⁻¹ * (ω q₀.val κ *
          φ ((B).leviEmbedding (Adeles F) (m * blockCompactLevi F d hd x) * q₀.val *
            AdelicGL.ofInfinite F n κ.val * a))) = _
      rw [h1]
      calc β x * ((leviHalfCharacter F B m : ℂ)⁻¹ * (ω q₀.val κ *
            φ ((B).leviEmbedding (Adeles F) (m * blockCompactLevi F d hd x) *
              ((pair F B (pInf κ) b₀).val * (q κ).val))))
          = ω q₀.val κ * (β x * ((leviHalfCharacter F B m : ℂ)⁻¹ *
            φ ((B).leviEmbedding (Adeles F) (m * blockCompactLevi F d hd x) *
              ((pair F B (pInf κ) b₀).val * (q κ).val)))) := by ring
        _ = _ := by
          rw [h2]
          ring
    rw [hw]
    exact Submodule.smul_mem _ _ (hT _ (hZ (Submodule.subset_span ⟨q κ, rfl⟩)) _)
  have hmemT : (fun m => ∫ κ, w κ m ∂(μK n)) ∈ T :=
    Langlands.Archimedean.InductionStages.integral_mem (μK n) T hwT hwint
  -- the slice at `q₀` is the integral of the `w κ`
  have hslice : normalizedSlice F B Θ q₀ = fun m => ∫ κ, w κ m ∂(μK n) := by
    funext m
    refine (hrep _ (Submodule.subset_span ⟨q₀, rfl⟩) m).symm.trans ?_
    have hin : ∀ x, β x * normalizedSlice F B Θ q₀ (m * blockCompactLevi F d hd x) =
        ∫ κ, H m x κ ∂(μK n) := by
      intro x
      have h3 : (leviHalfCharacter F B (m * blockCompactLevi F d hd x) : ℂ) =
          leviHalfCharacter F B m := by
        rw [map_mul, leviHalfCharacter_blockCompactLevi, mul_one]
      change β x * ((leviHalfCharacter F B (m * blockCompactLevi F d hd x) : ℂ)⁻¹ *
        ∫ κ, ω ((B).leviEmbedding (Adeles F) (m * blockCompactLevi F d hd x) * q₀.val) κ *
          φ ((B).leviEmbedding (Adeles F) (m * blockCompactLevi F d hd x) * q₀.val *
            AdelicGL.ofInfinite F n κ.val * a) ∂(μK n)) = _
      rw [h3]
      refine Eq.trans ?_ (integral_const_mul (β x) _).symm
      refine congrArg (β x * ·) ?_
      refine Eq.trans ?_ (integral_const_mul _ _).symm
      refine congrArg ((leviHalfCharacter F B m : ℂ)⁻¹ * ·) ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
      exact congrArg (· * φ ((B).leviEmbedding (Adeles F) (m * blockCompactLevi F d hd x) *
        q₀.val * AdelicGL.ofInfinite F n κ.val * a))
        (hωP _ ((B).leviInParabolic (Adeles F) (m * blockCompactLevi F d hd x)).property q₀.val κ)
    exact (integral_congr_ae (Filter.Eventually.of_forall hin)).trans
      (integral_integral_swap (hHint m))
  change normalizedSlice F B Θ q₀ ∈ blockCoefficientSpan F d hd S
  rw [hslice]
  exact hTS hmemT

end Averages

end Langlands.Automorphic.DiscreteHeckeIsolation
