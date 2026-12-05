import Langlands.Shimura.Unitary.HarrisUnitaryMultiplicityRepresentation
import Langlands.Shimura.Unitary.HarrisUnitaryCompactComparison
import Langlands.Shimura.Unitary.HarrisArithmeticQuotient
import Langlands.Representation.Archimedean.CompactCharacterIntertwiner
import Langlands.Representation.Archimedean.IntegratedFiniteVectors
import Langlands.Representation.Archimedean.IsotypicMultiplicityTrace

/-!
# A coefficient intertwiner from the product test at infinity

A nonzero value of the distinguished-factor test after compact character averaging
detects an intertwiner from the dual of the coefficient type of the other factors.
Left finiteness of the distinguished test places its values in the ambient
maximal-compact-finite vectors.
-/

noncomputable section

open MeasureTheory Langlands.Archimedean Langlands.Shimura.ClozelRealPlace
open scoped CompactlySupported

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

set_option hygiene false in
local notation "G₀" => (harrisArchimedeanInvolution n I d).unitary
set_option hygiene false in
local notation "G₁" => (noncompactInvolution n).unitary
set_option hygiene false in
local notation "K₀" => harrisUnitaryK n I d
set_option hygiene false in
local notation "K₁" => harrisUnitaryK n Unit ()
set_option hygiene false in
local notation "Kc" => harrisFactorComplement n d

omit [Fintype I] in
/-- The complementary factors form the closed subset of `K₀` with entry `1` at `d`. -/
theorem compactSpace_harrisFactorComplement : CompactSpace Kc := by
  let : CompactSpace (harrisUnitaryCompact n I d) := compactSpace_harrisUnitaryCompact n I d
  let : CompactSpace K₀ := (harrisUnitaryCompactComparison n I d).toHomeomorph.compactSpace
  let coord (k : K₀) := (((k : G₀) : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) :
    I → Matrix (Fin n) (Fin n) ℂ) d
  have hc : Continuous coord :=
    (continuous_apply d).comp (Units.continuous_val.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  let S : Set K₀ := {k | coord k = 1}
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isClosed_eq hc continuous_const).isCompact
  let inc (k : S) : Kc := ⟨k.1.val, mem_harrisFactorComplement_iff.mpr k.2⟩
  have hinc : Continuous inc := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact Function.Surjective.compactSpace hinc fun c =>
    ⟨⟨⟨c.val, harrisFactorComplement_le_harrisUnitaryK c.2⟩,
      mem_harrisFactorComplement_iff.mp c.2⟩, Subtype.ext rfl⟩

section Intertwiner

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {σ : G₀ →* E →L[ℂ] E} {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ G₀ W} {M : Subrepresentation (harrisFactorComplementRep ξK)}

set_option hygiene false in
local notation "ρ₁" => ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
  ((σ.comp (harrisFactorInclusion n d)).comp (K₁).subtype)

omit [Fintype I] in
private theorem mem_harrisUnitaryFinite_of_equivariant
    (T : Module.Dual ℂ M.toSubmodule →ₗ[ℂ] E)
    (hT : ∀ c : Kc, ∀ w, T (M.toRepresentation.dual c w) = σ c (T w))
    (hfinite : ∀ w, FiniteVectors.IsFiniteVector ρ₁ (T w)) (w : Module.Dual ℂ M.toSubmodule) :
    T w ∈ (harrisUnitaryFinite σ).toSubmodule := by
  let b := Module.finBasis ℂ (Module.Dual ℂ M.toSubmodule)
  let Z : Submodule ℂ E := ⨆ j, FiniteVectors.orbitSpan ρ₁ (T (b j))
  have hZ : FiniteDimensional ℂ Z := by
    have : ∀ j, Module.Finite ℂ (FiniteVectors.orbitSpan ρ₁ (T (b j))) :=
      fun j => hfinite (b j)
    exact Submodule.finite_iSup _
  apply Submodule.finiteDimensional_of_le (S₂ := Z)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  obtain ⟨a, ha, c, hc, hk⟩ := exists_harrisFactorInclusion_mul_of_mem k.val k.2
  let c' : Kc := ⟨c, hc⟩
  change σ k (T w) ∈ Z
  have hmul : σ k (T w) = ρ₁ ⟨a, ha⟩ (T (M.toRepresentation.dual c' w)) := by
    change σ k (T w) = σ (harrisFactorInclusion n d a) (T (M.toRepresentation.dual c' w))
    rw [hT c' w, hk, map_mul, mul_apply_eq_comp]
  rw [hmul, ← b.sum_repr (M.toRepresentation.dual c' w), map_sum, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, map_smul]
  exact Z.smul_mem _ (Submodule.mem_iSup_of_mem j (FiniteVectors.action_mem_orbitSpan ρ₁ _ _))

/-- Restrict an equivariant map for the complementary factors to the ambient
compact-finite vectors when all its values are finite under `K₁`. -/
def harrisCoefficientIntertwinerOfFiniteRange
    (T : Module.Dual ℂ M.toSubmodule →ₗ[ℂ] E)
    (hT : ∀ c : Kc, ∀ w, T (M.toRepresentation.dual c w) = σ c (T w))
    (hfinite : ∀ w, FiniteVectors.IsFiniteVector ρ₁ (T w)) :
    harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M := by
  refine ⟨T.codRestrict _ (mem_harrisUnitaryFinite_of_equivariant T hT hfinite), ?_⟩
  intro k hk
  let c : Kc := ⟨k.val, harrisFactorKProjection_eq_one_iff.mp hk⟩
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  change T ((harrisCoefficientPartRep M).dual k w) = σ k (T w)
  rw [harrisCoefficientPartRep_dual_eq M (c := c) rfl]
  exact hT c w

end Intertwiner

section Test

attribute [local instance] complexGroup_borelSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {σ : G₀ →* E →L[ℂ] E} {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ G₀ W} {M : Subrepresentation (harrisFactorComplementRep ξK)}

set_option hygiene false in
local notation "inc" => harrisFactorInclusion (I := I) n d

omit [Fintype I] in
/-- The character of the coefficient type is the inverse-character weight of its dual. -/
theorem trace_harrisComplementRep_dual_inv (c : Kc) :
    LinearMap.trace ℂ (Module.Dual ℂ M.toSubmodule) (M.toRepresentation.dual c⁻¹) =
      LinearMap.trace ℂ M.toSubmodule (M.toRepresentation c) := by
  rw [Representation.dual_apply, inv_inv c, LinearMap.trace_transpose']

omit [Fintype I] [CompleteSpace E] in
private theorem continuous_harrisFactorAction (hσ : IsContinuousRepresentation σ) :
    IsContinuousRepresentation (σ.comp inc) :=
  hσ.comp ((continuous_harrisFactorInclusion n d).comp continuous_fst |>.prodMk continuous_snd)

omit [Fintype I] [CompleteSpace E] in
private theorem continuous_harrisComplementAction (hσ : IsContinuousRepresentation σ) :
    IsContinuousRepresentation (σ.comp (Kc).subtype) :=
  hσ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

variable [MeasurableSpace Kc] [BorelSpace Kc] (ν : Measure Kc)
  [IsFiniteMeasure ν] [ν.IsMulLeftInvariant] (μU : Measure G₁) [μU.IsHaarMeasure]

omit [Fintype I] in
set_option maxHeartbeats 800000 in
/-- A nonzero value of the integrated test at `d` after averaging against `tr M`
gives a nonzero compact-factor intertwiner into the ambient finite vectors. -/
theorem exists_harrisCoefficientHom_of_characterIntegral (hσ : IsContinuousRepresentation σ)
    (hM : ∀ (ℓ : M.toSubmodule →ₗ[ℂ] ℂ) (w : M.toSubmodule),
      Continuous fun c : Kc => ℓ (M.toRepresentation c w))
    (f : C_c(G₁, ℂ)) (hf : IsBiFinite K₁ f)
    (Y : E →L[ℂ] E) (hY : ∀ x, Y x = ∫ a : G₁, f a • σ (inc a) x ∂μU)
    (x : E) (hx : Y (∫ c : Kc, LinearMap.trace ℂ M.toSubmodule (M.toRepresentation c) •
      σ c x ∂ν) ≠ 0) :
    ∃ T₀ : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M, T₀ ≠ 0 := by
  let : CompactSpace Kc := compactSpace_harrisFactorComplement
  have hdual (ℓ : Module.Dual ℂ M.toSubmodule →ₗ[ℂ] ℂ) (w : Module.Dual ℂ M.toSubmodule) :
      Continuous fun c : Kc => ℓ (M.toRepresentation.dual c w) := by
    obtain ⟨u, rfl⟩ := (Module.evalEquiv ℂ M.toSubmodule).surjective ℓ
    exact (hM w u).comp continuous_inv
  have hcomm (c : Kc) (y : E) : Y (σ c y) = σ c (Y y) := by
    have hYf (v : E) : Integrable (fun a : G₁ => f a • σ (inc a) v) μU ∧
        Y v = ∫ a, f a • σ (inc a) v ∂μU :=
      ⟨integrable_testWeightedOrbit μU _ (continuous_harrisFactorAction hσ) f v, hY v⟩
    exact (integral_commute (π := σ) (K := Kc) μU inc
      harrisFactorInclusion_commute_complement (f : G₁ → ℂ) hYf c y).symm
  have hx' : Y (∫ c : Kc, LinearMap.trace ℂ (Module.Dual ℂ M.toSubmodule)
      (M.toRepresentation.dual c⁻¹) • (σ.comp (Kc).subtype) c x ∂ν) ≠ 0 := by
    simp only [trace_harrisComplementRep_dual_inv, MonoidHom.comp_apply]
    exact hx
  obtain ⟨T, hT₀, hT, hR⟩ :=
    exists_intertwiner_of_compactCharacterIntegral ν (σ.comp (Kc).subtype)
      (continuous_harrisComplementAction hσ) M.toRepresentation.dual hdual Y hcomm x hx'
  have hf' : FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun k : K₁ => fun g : G₁ => f ((k : G₁)⁻¹ * g))) := by
    let : FiniteDimensional ℂ
        (Submodule.span ℂ (Set.range fun k : K₁ × K₁ => fun a : G₁ =>
          f ((k.1 : G₁) * a * (k.2 : G₁)))) := hf
    apply Submodule.finiteDimensional_of_le (S₂ :=
      Submodule.span ℂ (Set.range fun k : K₁ × K₁ => fun a : G₁ =>
        f ((k.1 : G₁) * a * (k.2 : G₁))))
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨(k⁻¹, 1), by simp⟩
  have hfinite (w : Module.Dual ℂ M.toSubmodule) :
      FiniteVectors.IsFiniteVector
        (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp ((σ.comp inc).comp (K₁).subtype))
        (T w) := by
    obtain ⟨v, hv⟩ := hR (LinearMap.mem_range_self T w)
    change Y v = T w at hv
    have hπ := continuous_harrisFactorAction hσ
    have hEq : testWeightedOrbitMap μU (σ.comp inc) hπ v f = T w :=
      (hY v).symm.trans hv
    exact Eq.mp (congrArg (fun y : E => FiniteVectors.IsFiniteVector
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp ((σ.comp inc).comp (K₁).subtype))
      y) hEq) (isFiniteVector_testWeightedOrbit_of_leftFinite μU (σ.comp inc) hπ K₁ f hf' v)
  let T₀ := harrisCoefficientIntertwinerOfFiniteRange T hT hfinite
  refine ⟨T₀, fun h => hT₀ (LinearMap.ext fun w => ?_)⟩
  exact congrArg (fun S : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M =>
    (S.1 w : E)) h

end Test

end Langlands.Shimura
