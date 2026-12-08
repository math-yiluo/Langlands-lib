import Langlands.Representation.RealReductive.Instances.Similitude
import Langlands.Representation.RealReductive.MaximalCompactProof
import Langlands.Shimura.PEL.HarrisNormOneTemperedCompact

/-!
# Compact subgroups and finite vectors for the Harris similitude group

The compact factor of the Harris stabilizer lies in the Cartan fixed subgroup.
Passing between these compact subgroups preserves finite vectors, and adjoining
the positive split centre preserves them when it acts by scalars.
-/

noncomputable section

open scoped TensorProduct
open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal

namespace Langlands.RealReductive.Bridge

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "R" => harrisSimilitude D C
local notation "K" => RealReductiveGroup.maximalCompact (harrisSimilitude D C)
local notation "K∞" => D.archimedeanCentralizer C
local notation "K₁" => normOneCompactStabilizer D C

/-- The Cartan fixed subgroup regarded inside the norm-one group. -/
abbrev harrisSimilitudeNormOneCompact : Subgroup G₁ :=
  letI : Module.Finite ℚ A := D.finite_rat
  (K).comap (G₁).subtype

local notation "L" => harrisSimilitudeNormOneCompact D C

/-- Every Cartan fixed point has multiplier of square one. -/
theorem harrisSimilitude_maximalCompact_le_normOne :
    letI : Module.Finite ℚ A := D.finite_rat
    K ≤ G₁ := by
  let : Module.Finite ℚ A := D.finite_rat
  intro g hg
  have hfix := ((R).mem_maximalCompact g).mp hg
  have hν := (similitudeReal_cartan_snd σ (D.realPositiveKottwitzHom C) g).symm.trans
    (congrArg (fun x : G => x.val.2) hfix)
  change g.val.2 ^ 2 = 1
  calc
    g.val.2 ^ 2 = g.val.2 * g.val.2 := pow_two _
    _ = g.val.2⁻¹ * g.val.2 := congrArg (· * g.val.2) hν.symm
    _ = 1 := inv_mul_cancel _

/-- The Cartan fixed subgroup as a subgroup of the norm-one group is compact. -/
theorem isCompact_harrisSimilitude_cartanOnNormOne : IsCompact (L : Set G₁) := by
  let : Module.Finite ℚ A := D.finite_rat
  exact (isClosed_normOne σ).isClosedEmbedding_subtypeVal.isCompact_preimage (R).isMaximalCompact.1

/-- The compact factor of the Harris stabilizer is contained in the Cartan fixed subgroup. -/
theorem normOneCompactStabilizer_le_harrisSimilitude_cartanOnNormOne : K₁ ≤ L := by
  let : Module.Finite ℚ A := D.finite_rat
  intro g hg
  let H := D.realPositiveKottwitzHom C
  have hν : g.val.val.2 = 1 := normOneCompactStabilizer_le_multiplierKernel D C hg
  have hνreal : (g.val.val.2 : ℝ) = 1 := congrArg Units.val hν
  have hcomm : (g.val.val.1 : ℝ ⊗[ℚ] A) * H.val.hom (-Complex.I) =
      H.val.hom (-Complex.I) * (g.val.val.1 : ℝ ⊗[ℚ] A) :=
    (D.mem_archimedeanCentralizer_iff C g.val).mp hg (-Complex.I)
  change g.val ∈ K
  apply ((R).mem_maximalCompact g.val).mpr
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change ((((similitudeReal σ H).cartan g.val).val.1 : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) =
      g.val.val.1
    rw [similitudeReal_cartan_fst_eq_smul, hνreal, inv_one, one_smul,
      ← hcomm, mul_assoc, H.val.hom_neg_I_mul_hom_I, mul_one]
  · change ((similitudeReal σ H).cartan g.val).val.2 = _
    rw [similitudeReal_cartan_snd, hν, inv_one]

variable {V : Type h} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (D.rationalInvolution.Points ℝ) V)

/-- When positive scalars act through a character, the Harris stabilizer and its
compact factor give the same orbit span. -/
private theorem orbitSpan_harrisStabilizer_eq {ψ : positiveRealScalars →* ℂˣ}
    (hψ : ∀ (r : positiveRealScalars) (x : V), ρ (scalarPoint σ r.val) x = (ψ r : ℂ) • x)
    (x : V) :
    FiniteVectors.orbitSpan (ρ.comp (K∞).subtype) x =
      FiniteVectors.orbitSpan ((ρ.comp (G₁).subtype).comp (K₁).subtype) x := by
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨k, rfl⟩
  · let r : positiveRealScalars := ⟨scale σ k.val, scale_mem_positiveRealScalars σ k.val⟩
    let k₁ := normOneCompactProjection D C k
    change ρ k.val x ∈ _
    rw [← scalarPoint_mul_normalized σ k.val, map_mul, Module.End.mul_apply,
      hψ r (ρ (normalized σ k.val).val x)]
    exact Submodule.smul_mem _ _ (FiniteVectors.action_mem_orbitSpan _ k₁ x)
  · exact FiniteVectors.action_mem_orbitSpan _ (normOneCompactInclusion D C k) x

/-- The generic Cartan fixed subgroup and the full Harris stabilizer give the same
finite vectors when the positive central scalars act by a character. -/
theorem finitePart_harrisSimilitude_eq {ψ : positiveRealScalars →* ℂˣ}
    (hψ : ∀ (r : positiveRealScalars) (x : V), ρ (scalarPoint σ r.val) x = (ψ r : ℂ) • x) :
    letI : Module.Finite ℚ A := D.finite_rat
    (FiniteVectors.subrepresentation (ρ.comp (K).subtype)).toSubmodule =
      (FiniteVectors.subrepresentation (ρ.comp (K∞).subtype)).toSubmodule := by
  let : Module.Finite ℚ A := D.finite_rat
  trans (FiniteVectors.subrepresentation ((ρ.comp (G₁).subtype).comp (L).subtype)).toSubmodule
  · have horbit (x : V) : Set.range (fun k : K => ρ k.val x) =
        Set.range (fun k : L => ρ k.val.val x) := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨⟨⟨k.val, harrisSimilitude_maximalCompact_le_normOne D C k.property⟩,
          k.property⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨⟨k.val.val, k.property⟩, rfl⟩
    ext x
    change Module.Finite ℂ (Submodule.span ℂ (Set.range (fun k : K => ρ k.val x))) ↔
      Module.Finite ℂ (Submodule.span ℂ (Set.range (fun k : L => ρ k.val.val x)))
    rw [horbit x]
  · rw [finitePart_eq_of_normOneCompactStabilizer_le D C (ρ.comp (G₁).subtype) L
      (isCompact_harrisSimilitude_cartanOnNormOne D C)
      (normOneCompactStabilizer_le_harrisSimilitude_cartanOnNormOne D C)]
    ext x
    change Module.Finite ℂ (FiniteVectors.orbitSpan ((ρ.comp (G₁).subtype).comp (K₁).subtype) x) ↔
      Module.Finite ℂ (FiniteVectors.orbitSpan (ρ.comp (K∞).subtype) x)
    rw [orbitSpan_harrisStabilizer_eq D C ρ hψ x]

end Langlands.RealReductive.Bridge
