import Langlands.Endoscopy.Weighted.FacetChartHeightImage
import Langlands.Endoscopy.Weighted.FacetChartFundamental
import Langlands.Geometry.Building.Kottwitz.ChamberProof

/-! # The image of rational character heights in a tame chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open GroupScheme.AlgebraicFundamentalGroup Geometry.Building Geometry.Building.Kottwitz
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 180000

namespace ChartHeightImage

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} (C : Chart R P) {t : Transport R k}

local notation "K" => SeparableClosure F
local notation "U" => UnramifiedClosure F
local notation "Y" => D.X →ₗ[ℤ] ℤ

/-- The signed class of a height representative in the inertia coinvariants.
The sign compensates for the minus order in `valuationHeight`. -/
def heightClass : (Y) →ₗ[ℤ] FundamentalInertia F U K C.G C.redG :=
  -((fundamentalInertiaProjection F U K C.G C.redG).comp (toFundamental C))

theorem heightClass_surjective : Function.Surjective (heightClass C) := by
  intro x
  obtain ⟨y, hy⟩ := Representation.Coinvariants.mk_surjective
    ((fundamentalGroupGalois F C.G K C.redG).comp (relativeInertia F U K).subtype) (-x)
  obtain ⟨μ₀, rfl⟩ := toFundamental_surjective C y
  exact ⟨μ₀, (congrArg Neg.neg hy).trans (neg_neg x)⟩

variable {C}

/-- On projecting to the fundamental group the tame inertia differences give
exactly the generators of the intrinsic inertia relations. -/
theorem heightClass_ker (ht : C.Realizes t) :
    (heightClass C).ker.toAddSubgroup = AddSubgroup.closure (D.datum.coroot' '' R ∪
      {x | ∃ (μ₀ : Y) (τ : TameOperator k), τ.gamma = 1 ∧
        x = μ₀.comp (t.weight τ).toLinearMap - μ₀}) := by
  let Δ : Set (Y) := {x | ∃ (μ₀ : Y) (τ : TameOperator k), τ.gamma = 1 ∧
    x = μ₀.comp (t.weight τ).toLinearMap - μ₀}
  let ρ := (fundamentalGroupGalois F C.G K C.redG).comp (relativeInertia F U K).subtype
  have hmap : (Submodule.span ℤ Δ).map (toFundamental C) =
      Representation.Coinvariants.ker ρ := by
    rw [Submodule.map_span, Representation.Coinvariants.ker]
    apply congrArg (Submodule.span ℤ)
    ext z
    constructor
    · rintro ⟨_, ⟨μ₀, τ, hi, rfl⟩, rfl⟩
      obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B τ
      have hmem := (inertia_iff hσ).mpr hi
      refine ⟨(⟨σ⁻¹, (relativeInertia F U K).inv_mem hmem⟩, toFundamental C μ₀), ?_⟩
      rw [map_sub, toFundamental_action ht hσ]
      rfl
    · rintro ⟨⟨σ, y⟩, rfl⟩
      obtain ⟨μ₀, rfl⟩ := toFundamental_surjective C y
      obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ.val⁻¹
      have hi := (inertia_iff hτ).mp ((relativeInertia F U K).inv_mem σ.property)
      refine ⟨_, ⟨μ₀, τ, hi, rfl⟩, ?_⟩
      rw [map_sub, toFundamental_action ht hτ, inv_inv]
      rfl
  rw [heightClass, LinearMap.ker_neg, LinearMap.ker_comp,
    ← Submodule.span_int_eq_addSubgroupClosure, Submodule.span_union]
  change ((Representation.Coinvariants.ker ρ).mkQ.ker.comap (toFundamental C)).toAddSubgroup = _
  rw [Submodule.ker_mkQ, ← hmap, Submodule.comap_map_eq, toFundamental_ker, sup_comm]

/-- Test fixedness only after passing to coinvariants. -/
theorem fixed_class_iff (ht : C.Realizes t) (μ₀ : Y) :
    heightClass C μ₀ ∈ ReductiveInvariantTarget F C.G C.redG ↔
      ∀ τ, μ₀.comp (t.weight τ).toLinearMap - μ₀ ∈ (heightClass C).ker.toAddSubgroup := by
  let γ₀ := fundamentalGammaRepresentation F U K C.G C.redG
  have he {τ : TameOperator k} {σ : Gal(K/F)} (hσ : τ.RealizedBy B σ) :
      μ₀.comp (t.weight τ).toLinearMap - μ₀ ∈ (heightClass C).ker.toAddSubgroup ↔
        γ₀ ((σ⁻¹).restrictNormal U) (heightClass C μ₀) = heightClass C μ₀ := by
    change heightClass C (μ₀.comp (t.weight τ).toLinearMap - μ₀) = 0 ↔ _
    rw [map_sub, sub_eq_zero]
    have hh : heightClass C (μ₀.comp (t.weight τ).toLinearMap) =
        γ₀ ((σ⁻¹).restrictNormal U) (heightClass C μ₀) := by
      change -inertiaProjection F U K (fundamentalGroupGalois F C.G K C.redG)
          (toFundamental C (μ₀.comp (t.weight τ).toLinearMap)) =
        inertiaGammaRepresentation F U K (fundamentalGroupGalois F C.G K C.redG)
          ((σ⁻¹).restrictNormal U) (-inertiaProjection F U K
            (fundamentalGroupGalois F C.G K C.redG) (toFundamental C μ₀))
      rw [map_neg, inertiaGammaRepresentation_restrict, toFundamental_action ht hσ]
    rw [hh]
  constructor
  · intro h τ
    obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B τ
    exact (he hσ).mpr (h _)
  · intro h δ₀
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := U) (E := K) δ₀
    obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ⁻¹
    have e := (he hτ).mp (h τ)
    rw [inv_inv] at e
    exact e

/-- A signed representative recovers the height on every rational character. -/
theorem height_eq (g : rationalPoints C.G) (μ₀ : Y)
    (hg : (reductiveInvariantInclusion F C.G C.redG
      (reductiveKottwitzRational F C.G C.redG g)).toAdd = heightClass C μ₀)
    (χ : rationalCharacters C.G) :
    valuationHeight C.G g χ = (μ₀ (LeviHeight.restrict C.p C.L χ) : ℝ) := by
  let ν := (coordinates C).symm μ₀
  have hp : heightClass C μ₀ = fundamentalInertiaProjection F U K C.G C.redG
      (project C.redG (presentation C) (-ν)) := by
    rw [map_neg, map_neg]
    rfl
  have h := character_order C.redG (presentation C) g (-ν) (hg.trans hp) χ
  have he : latticePairing _ (characterLattice.baseChange (algebraBaseMap F K) C.p.torus
      (characterRestrict C.p.inclusion χ)) ν = μ₀ (LeviHeight.restrict C.p C.L χ) := by
    erw [← LeviHeightProof.weight_restrict C.p C.L χ, ← coordinates_apply C]
    exact DFunLike.congr_fun ((coordinates C).apply_symm_apply μ₀) _
  change latticePairing _ (characterLattice.baseChange (algebraBaseMap F K) C.p.torus
    (characterRestrict C.p.inclusion χ)) (-ν) = _ at h
  rw [map_neg, he] at h
  change -((Plancherel.rationalCharacterValuation C.G g).toAdd χ : ℝ) = _
  rw [← h, Int.cast_neg, neg_neg]

end ChartHeightImage

open ChartHeightImage

/-- The Kottwitz image formula for a realized chart, without apartment hypotheses. -/
theorem chartHeightImage : ChartHeightImageStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C t ht l _ _
  dsimp only
  rw [← heightClass_ker ht]
  constructor
  · rintro ⟨g, hg⟩
    let z := (reductiveKottwitzRational F C.G C.redG g).toAdd
    obtain ⟨μ₀, hμ⟩ := heightClass_surjective C z.val
    refine ⟨μ₀, (fixed_class_iff ht μ₀).mp (by rw [hμ]; exact z.property), ?_⟩
    intro χ hf hc
    obtain ⟨ψ, rfl⟩ := exists_restrict ht χ hf hc
    have he := (hg ψ).symm.trans (height_eq (C := C) g μ₀ hμ.symm ψ)
    exact_mod_cast he
  · rintro ⟨μ₀, hμ, he⟩
    let z : ReductiveInvariantTarget F C.G C.redG :=
      ⟨heightClass C μ₀, (fixed_class_iff ht μ₀).mpr hμ⟩
    obtain ⟨g, hg⟩ := (Kottwitz.chamber F C.G C.redG).1 (Multiplicative.ofAdd z)
    refine ⟨g, fun χ => ?_⟩
    have hv := height_eq (C := C) g μ₀ (by rw [hg]; rfl) χ
    rw [hv, he _ (fixed_restrict ht χ) (fun _ ha => LeviHeight.restrict_coroot C.p C.L χ ha),
      Rat.cast_intCast]

end Langlands.Endoscopy.Weighted.Facet
