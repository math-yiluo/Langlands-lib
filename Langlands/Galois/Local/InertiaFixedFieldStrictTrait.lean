import Langlands.Galois.Local.InertiaFieldPoint
import Langlands.Galois.Local.SpectralIntegerExtensions
import Langlands.Geometry.FormalGroup.CompletedUnramifiedCoefficients
import WeilConjectures.Mathlib.RingTheory.Henselian

/-! # The strict trait of the inertia fixed field in a chosen separable closure -/

noncomputable section

universe u

open IsLocalRing ValuativeRel
open scoped NNReal

namespace Langlands.LocalGalois

section SpectralEquiv

variable {K L M : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  [Field M] [Algebra K M] [Algebra.IsAlgebraic K M]

/-- An algebra equivalence restricts to the spectral integer rings. -/
def extensionIntegersEquiv (e : L ≃ₐ[K] M) :
    extensionIntegers K L ≃+* extensionIntegers K M where
  toFun := extensionIntegersMap e.toAlgHom
  invFun := extensionIntegersMap e.symm.toAlgHom
  left_inv x := Subtype.ext (e.symm_apply_apply (x : L))
  right_inv x := Subtype.ext (e.apply_symm_apply (x : M))
  map_mul' := map_mul (extensionIntegersMap e.toAlgHom)
  map_add' := map_add (extensionIntegersMap e.toAlgHom)

private theorem autCongr_mem_inertia (e : L ≃ₐ[K] M) (σ : Gal(L/K))
    (hσ : σ ∈ inertia K L) : e.autCongr σ ∈ inertia K M := by
  rw [mem_inertia_iff] at hσ ⊢
  let eO := extensionIntegersEquiv e
  have hcomm (x : extensionIntegers K L) :
      eO (integerAut K L σ x) = integerAut K M (e.autCongr σ) (eO x) := by
    apply Subtype.ext
    change e (σ (x : L)) = e (σ (e.symm (e (x : L))))
    rw [e.symm_apply_apply]
  intro y
  obtain ⟨x, rfl⟩ := eO.surjective y
  rw [← hcomm]
  simpa only [ResidueField.mapEquiv_apply, ResidueField.map_residue, RingEquiv.coe_toRingHom] using
    congrArg (ResidueField.mapEquiv eO) (hσ x)

/-- Conjugation by an equivalence of extensions preserves inertia. -/
theorem autCongr_mem_inertia_iff (e : L ≃ₐ[K] M) (σ : Gal(L/K)) :
    e.autCongr σ ∈ inertia K M ↔ σ ∈ inertia K L := by
  refine ⟨fun h => ?_, autCongr_mem_inertia e σ⟩
  simpa only [← AlgEquiv.autCongr_symm, MulEquiv.symm_apply_apply] using
    autCongr_mem_inertia e.symm (e.autCongr σ) h

end SpectralEquiv

namespace SepClosed

section

variable (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local instance inertiaStrictTraitNormedField : NontriviallyNormedField K := localNormedField K
local instance inertiaStrictTraitUltrametric : IsUltrametricDist K := localNormedField_ultrametric K
local instance inertiaStrictTraitComplete : CompleteSpace K := localNormedField_complete K

local notation "E" => absoluteInertiaFixedField K Ω
local notation "E₀" => Separable.inertiaFixedField K
local notation "W₀" => Separable.fixedFieldIntegers K

/-- The spectral valuation on the fixed field of inertia in the chosen closure. -/
def absoluteInertiaFixedFieldValuation : Valuation E ℝ≥0 := spectralValuation K E

/-- The valuation ring of the inertia fixed field in the chosen closure. -/
abbrev absoluteInertiaFixedFieldIntegers : ValuationSubring E :=
  (absoluteInertiaFixedFieldValuation K Ω).valuationSubring

local notation "W" => absoluteInertiaFixedFieldIntegers K Ω

instance absoluteInertiaFixedFieldValuation_extends :
    (valuation K).HasExtension (absoluteInertiaFixedFieldValuation K Ω) where
  val_isEquiv_comap x y := by
    change valuation K x ≤ valuation K y ↔
      spectralNorm K E (algebraMap K E x) ≤ spectralNorm K E (algebraMap K E y)
    simp only [spectralNorm_extends]
    exact (localNormedField_le K x y).symm

instance absoluteInertiaFixedFieldIntegers_algebra : Algebra 𝒪[K] W :=
  Valuation.HasExtension.instAlgebraInteger (vR := valuation K)
    (vA := absoluteInertiaFixedFieldValuation K Ω)

instance absoluteInertiaFixedFieldIntegers_isLocalHom :
    IsLocalHom (algebraMap 𝒪[K] W) :=
  Valuation.HasExtension.instIsLocalHomValuationInteger

/-- An equivalence of separable closures restricts to the inertia fixed fields. -/
def absoluteInertiaFixedFieldEquiv (e : SeparableClosure K ≃ₐ[K] Ω) : E₀ ≃ₐ[K] E := by
  refine (IntermediateField.equivMap E₀ e.toAlgHom).trans (IntermediateField.equivOfEq ?_)
  ext z
  obtain ⟨x, rfl⟩ := e.surjective z
  rw [IntermediateField.mem_map]
  change (∃ y ∈ E₀, e y = e x) ↔ e x ∈ E
  simp only [e.injective.eq_iff]
  rw [show (∃ y ∈ E₀, y = x) ↔ x ∈ E₀ from
    ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩]
  change (∀ τ : Separable.separableInertia K, τ.1 x = x) ↔
    (∀ σ : absoluteInertia K Ω, σ.1 (e x) = e x)
  constructor
  · intro hx σ
    let τ := e.autCongr.symm σ.1
    have he : e.autCongr τ = σ.1 := e.autCongr.apply_symm_apply σ.1
    have hτ : τ ∈ Separable.separableInertia K := (autCongr_mem_inertia_iff e τ).mp
      (he.symm ▸ σ.2)
    rw [← he, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      e.symm_apply_apply, hx ⟨τ, hτ⟩]
  · intro hx τ
    have hσ : e.autCongr τ.1 ∈ absoluteInertia K Ω :=
      (autCongr_mem_inertia_iff e τ.1).mpr τ.2
    apply e.injective
    simpa only [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, e.symm_apply_apply] using
      hx ⟨e.autCongr τ.1, hσ⟩

/-- Comparison with the integer ring constructed in the canonical separable closure. -/
def absoluteInertiaFixedFieldIntegersEquiv (e : SeparableClosure K ≃ₐ[K] Ω) : W₀ ≃+* W :=
  (Separable.fixedFieldIntegersEquiv K).trans
    (extensionIntegersEquiv (absoluteInertiaFixedFieldEquiv K Ω e))

theorem absoluteInertiaFixedFieldIntegersEquiv_comp (e : SeparableClosure K ≃ₐ[K] Ω) :
    (absoluteInertiaFixedFieldIntegersEquiv K Ω e).toRingHom.comp
      (Separable.integerToFixedField K) = algebraMap 𝒪[K] W := by
  refine RingHom.ext fun x => Subtype.ext ?_
  exact (absoluteInertiaFixedFieldEquiv K Ω e).commutes (x : K)

end

/-- The inertia fixed field in a chosen separable closure has a strictly Henselian discrete
valuation ring, with algebraically closed residue field algebraic over the base residue field
and with maximal ideal generated by the base maximal ideal. -/
def InertiaFixedFieldStrictTraitStatement : Prop :=
  ∀ (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω],
    let W := absoluteInertiaFixedFieldIntegers K Ω
    IsDiscreteValuationRing W ∧ HenselianLocalRing W ∧
      IsAlgClosure 𝓀[K] (ResidueField W) ∧
        (maximalIdeal 𝒪[K]).map (algebraMap 𝒪[K] W) = maximalIdeal W

/-- Transport the arithmetic of the canonical separable inertia field along the equivalence
of closures, using the commuting integer maps to transport the residue algebra and ideal. -/
theorem inertiaFixedFieldStrictTrait : InertiaFixedFieldStrictTraitStatement.{u} := by
  intro K Ω _ _ _ _ _ _ _
  dsimp only
  let W₀ := Separable.fixedFieldIntegers K
  let W := absoluteInertiaFixedFieldIntegers K Ω
  let e := IsSepClosure.equiv K (SeparableClosure K) Ω
  let eO := absoluteInertiaFixedFieldIntegersEquiv K Ω e
  have hbase := absoluteInertiaFixedFieldIntegersEquiv_comp K Ω e
  obtain ⟨hres, _, _, hDVR, hHensel⟩ := Separable.separableUnramifiedArithmetic K
  let : IsDiscreteValuationRing W₀ := hDVR
  let : HenselianLocalRing W₀ := hHensel
  let : IsLocalHom eO.toRingHom := ⟨fun x hx => (isUnit_map_iff eO x).mp hx⟩
  refine ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eO,
    .of_ringEquiv eO, ?_, ?_⟩
  · let eκ := ResidueField.mapEquiv eO
    let : Algebra 𝓀[K] (ResidueField W₀) := (Separable.residueToFixedField K).toAlgebra
    let : IsAlgClosure 𝓀[K] (ResidueField W₀) := hres
    let : IsAlgClosed (ResidueField W₀) := IsAlgClosure.isAlgClosed 𝓀[K]
    refine ⟨IsAlgClosed.of_ringEquiv _ _ eκ, ?_⟩
    apply Algebra.IsAlgebraic.ringHom_of_comp_eq (RingHom.id 𝓀[K]) eκ
      Function.injective_id eκ.surjective
    ext x
    obtain ⟨x, rfl⟩ := residue_surjective x
    change ResidueField.map (algebraMap 𝒪[K] W) (residue _ x) =
      eκ (ResidueField.map (Separable.integerToFixedField K) (residue _ x))
    rw [ResidueField.mapEquiv_apply, ResidueField.map_residue, ResidueField.map_residue,
      ResidueField.map_residue]
    exact congrArg (residue _) (congrArg (fun f : 𝒪[K] →+* W => f x) hbase).symm
  · rw [← hbase, ← Ideal.map_map, ← Separable.fixedFieldMaximalIdeal_eq_map K,
      ← maximalIdeal_comap eO.toRingHom]
    exact Ideal.map_comap_of_surjective (f := eO.toRingHom) eO.surjective _

end SepClosed

end Langlands.LocalGalois
