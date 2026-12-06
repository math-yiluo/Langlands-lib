import Langlands.Global.CompactQuotientFiniteLevelIntertwiner
import Langlands.Global.AdelicCanonicalProbabilityMeasure
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Global.FiniteAdelicGroupCompactOpenBasisProof

/-! # Finite-level localization on the canonical adelic quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.RestrictionSplitCentre

open AdelicGroupPoints Langlands.GroupScheme Langlands.TraceFormula

variable {F : Type} [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

set_option hygiene false in
local notation "G∞" => InfiniteAdelicGroupPoints F G
set_option hygiene false in
local notation "Gf" => FiniteAdelicGroupPoints F G
set_option hygiene false in
local notation "Γ" => canonicalRationalSubgroup F G
set_option hygiene false in
local notation "X" => CanonicalQuotient F G
set_option hygiene false in
local notation "μ" => canonicalMeasure F G

/-- The canonical subgroup in infinite and finite product coordinates. -/
def canonicalProductSubgroup : Subgroup (G∞ × Gf) :=
  (Γ).map (split F G).toMonoidHom

set_option hygiene false in
local notation "Γp" => canonicalProductSubgroup G
set_option hygiene false in
local notation "Xp" => LeftCosetSpace Γp

private local instance : MeasurableSpace Xp := borel Xp
private local instance : BorelSpace Xp := ⟨rfl⟩

private theorem split_mem_canonicalProductSubgroup (x : AdelicGroupPoints F G) :
    split F G x ∈ Γp ↔ x ∈ Γ := by
  constructor
  · rintro ⟨y, hy, he⟩
    have h : y = x := (split F G).injective he
    exact h ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

/-- Split each representative of the canonical quotient into its two adelic factors. -/
def canonicalProductHomeomorph : X ≃ₜ Xp :=
  Homeomorph.Quotient.congr (split F G).toHomeomorph (by
    intro x y
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change y * x⁻¹ ∈ Γ ↔ split F G y * (split F G x)⁻¹ ∈ Γp
    rw [← map_inv, ← map_mul, split_mem_canonicalProductSubgroup G])

set_option hygiene false in
local notation "e" => canonicalProductHomeomorph G

private theorem canonicalProductHomeomorph_rightTranslate (a : AdelicGroupPoints F G) (x : X) :
    e (LeftCosetSpace.rightTranslate Γ a x) =
      LeftCosetSpace.rightTranslate Γp (split F G a) (e x) := by
  obtain ⟨g, rfl⟩ := LeftCosetSpace.mk_surjective Γ x
  change LeftCosetSpace.mk Γp (split F G (g * a)) =
    LeftCosetSpace.mk Γp (split F G g * split F G a)
  rw [map_mul]

/-- Push forward the canonical measure along the product identification. -/
def canonicalProductMeasure : Measure Xp := (μ).map e

set_option hygiene false in
local notation "μp" => canonicalProductMeasure G

variable (hG : IsConnectedReductive G)

include hG in
private theorem canonicalProductQuotient_t2Space : T2Space Xp :=
  letI : T2Space X := canonicalQuotient_t2Space F G centralSplitTorusCharacter hG
  (e).t2Space

include hG in
private theorem canonicalProductMeasure_rightInvariant (a : G∞ × Gf) :
    MeasurePreserving (LeftCosetSpace.rightTranslate Γp a) μp μp := by
  let : BorelSpace X := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  let x := (split F G).symm a
  have hr := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG x
  have he : MeasurePreserving e μ μp := (e).continuous.measurable.measurePreserving μ
  have hi : MeasurePreserving (e).symm μp μ :=
    MeasurableEquiv.measurePreserving_symm μ (e).toMeasurableEquiv
  have h := he.comp (hr.comp hi)
  convert h using 1
  funext q
  change LeftCosetSpace.rightTranslate Γp a q =
    e (LeftCosetSpace.rightTranslate Γ x ((e).symm q))
  rw [canonicalProductHomeomorph_rightTranslate G, Homeomorph.apply_symm_apply,
    ContinuousMulEquiv.apply_symm_apply]

set_option hygiene false in
local notation "R" => canonicalL2BoundedRightAction hG
set_option hygiene false in
local notation "Rp" => quotientRightRegular Γp μp (canonicalProductMeasure_rightInvariant G hG)

/-- Isometric transport into the product quotient with its pushed-forward measure. -/
def canonicalProductL2 : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μp :=
  letI : BorelSpace X := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  Lp.compMeasurePreservingₗᵢ ℂ (e).symm
    (MeasurableEquiv.measurePreserving_symm μ (e).toMeasurableEquiv)

set_option maxRecDepth 10000 in
theorem canonicalProductL2_rightAction (a : AdelicGroupPoints F G) (f : Lp ℂ 2 μ) :
    canonicalProductL2 G hG (R a f) = Rp (split F G a) (canonicalProductL2 G hG f) := by
  let : BorelSpace X := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  have hi : MeasurePreserving (e).symm μp μ :=
    MeasurableEquiv.measurePreserving_symm μ (e).toMeasurableEquiv
  have hr := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG a
  have hp := canonicalProductMeasure_rightInvariant G hG (split F G a)
  change Lp.compMeasurePreserving _ hi (Lp.compMeasurePreserving _ hr f) =
    Lp.compMeasurePreserving _ hp (Lp.compMeasurePreserving _ hi f)
  rw [← Lp.compMeasurePreserving_comp_apply f hr hi, ← Lp.compMeasurePreserving_comp_apply f hi hp]
  congr 1
  congr 1
  funext q
  apply (e).injective
  change e (LeftCosetSpace.rightTranslate Γ a ((e).symm q)) =
    e ((e).symm (LeftCosetSpace.rightTranslate Γp (split F G a) q))
  rw [canonicalProductHomeomorph_rightTranslate G, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (ρ : G∞ →* (V →L[ℂ] V))

/-- A nonzero archimedean intertwiner into the compact canonical adelic quotient
localizes to a cocompact discrete subgroup of the archimedean group, provided
the canonical subgroup is discrete. -/
theorem exists_canonicalFiniteLevelRealIntertwiner
    (hX : CompactSpace X) (hΓ : IsDiscrete (Γ : Set (AdelicGroupPoints F G)))
    (J : V →L[ℂ] Lp ℂ 2 μ) (hne : J ≠ 0)
    (hJ : ∀ g v, J (ρ g v) = R (ofInfinite F G g) (J v)) :
    ∃ (Δ : Subgroup G∞) (_ : DiscreteTopology Δ) (_ : CompactSpace (LeftCosetSpace Δ)),
      letI : MeasurableSpace (LeftCosetSpace Δ) := borel _
      ∃ (ν : Measure (LeftCosetSpace Δ)) (_ : IsFiniteMeasure ν)
        (hν : ∀ g, MeasurePreserving (LeftCosetSpace.rightTranslate Δ g) ν ν),
      ∃ T : V →L[ℂ] Lp ℂ 2 ν, T ≠ 0 ∧
        ∀ g v, T (ρ g v) = Lp.compMeasurePreserving _ (hν g) (T v) := by
  let : CompactSpace X := hX
  let : CompactSpace Xp := (e).compactSpace
  let : T2Space Xp := canonicalProductQuotient_t2Space G hG
  let : IsFiniteMeasure μ := canonicalMeasure_isFiniteMeasure hG
  let : IsFiniteMeasure μp := Measure.isFiniteMeasure_map μ _
  let : (μp).Regular := inferInstance
  let U := canonicalProductL2 G hG
  let Jp := U.toContinuousLinearMap.comp J
  have hJp0 : Jp ≠ 0 := by
    intro hzero
    apply hne
    apply ContinuousLinearMap.ext
    intro v
    apply U.injective
    change Jp v = U 0
    rw [map_zero, hzero, zero_apply]
  have hJp (g : G∞) (v : V) : Jp (ρ g v) = Rp (g, 1) (Jp v) := by
    change U (J (ρ g v)) = Rp (g, 1) (U (J v))
    rw [hJ, canonicalProductL2_rightAction, ofInfinite_eq_pair]
    rw [show split F G (pair F G g 1) = (g, 1) from (split F G).apply_symm_apply (g, 1)]
  have hbasis := (finiteAdelicGroupCompactOpenBasis F G).2
  obtain ⟨K, hK, b, T, hT, hTe⟩ :=
    LeftCosetSpace.exists_finiteLevelRealIntertwiner Γp μp
      (canonicalProductMeasure_rightInvariant G hG) hbasis ρ Jp hJp0 hJp
  have hΓp : IsDiscrete (Γp : Set (G∞ × Gf)) :=
    hΓ.image (split F G).toHomeomorph.isInducing
  let : DiscreteTopology Γp := SetLike.isDiscrete_iff_discreteTopology.mp hΓp
  let Δ := LeftCosetSpace.finiteLevelRealSubgroup Γp K b
  have hd : DiscreteTopology Δ := LeftCosetSpace.discreteTopology_finiteLevelRealSubgroup Γp K b hK
  have hc : CompactSpace (LeftCosetSpace Δ) :=
    LeftCosetSpace.compactSpace_finiteLevelRealQuotient Γp K b
  refine ⟨Δ, hd, hc, ?_⟩
  let : MeasurableSpace (LeftCosetSpace Δ) := borel _
  let : BorelSpace (LeftCosetSpace Δ) := ⟨rfl⟩
  let ν := LeftCosetSpace.finiteLevelRealMeasure Γp K b μp
  let hν (g : G∞) := LeftCosetSpace.finiteLevelRealMeasure_rightTranslate Γp K b μp
    (g, 1) (canonicalProductMeasure_rightInvariant G hG (g, 1))
  exact ⟨ν, inferInstance, hν, T, hT, hTe⟩

end Langlands.Global.RestrictionSplitCentre
