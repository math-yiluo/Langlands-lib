import Langlands.HarmonicAnalysis.ActionStableIntegralCalculus
import Langlands.Representation.NormalizedIntertwining.CocycleStableJacquet

/-! # Jacquet integrals stabilized relative to a Levi action are values of the extended functional

The acting group `G` is abstract: it acts on the integration domain, any two of its compact
subgroups are contained in a common compact open subgroup, compact open additive subgroups have
stable hulls, and every
rectangular conjugation `x ↦ u₂⁻¹ x u₁` by upper unipotent blocks is the action of an element
of `G`. The module `CocycleLeviJacquetValue` takes for `G` the Levi action of
`Shahidi/LeviJacquetIntegral`. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory
open Jacquet.Localization RankinSelberg.TwoBlockDeformation

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local instance leviStableJacquetTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance leviStableJacquetValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance leviStableJacquetLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance leviStableJacquetT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance leviStableJacquetSecondCountable : SecondCountableTopology F.Carrier :=
  F.canonicalTopologicalData.secondCountableTopology
local instance leviStableJacquetMeasurableSpace : MeasurableSpace F.Carrier := borel F.Carrier
local instance leviStableJacquetBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩

variable (m n : ℕ) (ψ : UnitaryAdditiveCharacter F.Carrier)
  {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)

local notation "Mat" => Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier

variable (G : Type*) [Group G] [TopologicalSpace G]
  [DistribMulAction G (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)]

/-- Every rectangular conjugation `x ↦ u₂⁻¹ x u₁` by upper unipotent blocks is the action of
an element of `G`. -/
def ContainsUnipotentConjugations : Prop :=
  ∀ (u₁ : upperUnipotent (m + 1) F.Carrier) (u₂ : upperUnipotent (n + 1) F.Carrier),
    ∃ g₀ : G, ∀ x : Mat, g₀ • x = Shahidi.rectangularConj u₂.val u₁.val x

variable {m n ψ π₁ π₂ G}

/-- Radical translation: right translation by `n(y)` multiplies the stable value by the
radical character. -/
theorem actionJacquet_rightTranslate_intertwiningUnipotent {V : Type uV} [AddCommGroup V]
    [Module ℂ V] (ℓ : V →ₗ[ℂ] ℂ) (μ : Measure Mat) [μ.IsAddHaarMeasure]
    {f : GeneralLinear (m + 1 + (n + 1)) F.Carrier → V} {z : ℂ}
    (hf : HasActionStableIntegral G μ (Shahidi.jacquetIntegrand m n ψ ℓ f) z) (y : Mat) :
    HasActionStableIntegral G μ
      (Shahidi.jacquetIntegrand m n ψ ℓ
        (fun g => f (g * Shahidi.intertwiningUnipotent (m + 1) (n + 1) F.Carrier y)))
      ((Shahidi.intertwiningCharacter m n ψ (Multiplicative.ofAdd y) : ℂ) * z) := by
  let : MeasurableAdd Mat := inferInstanceAs (MeasurableAdd (Fin (n + 1) → Fin (m + 1) → F.Carrier))
  exact ((HasActionStableIntegral.comp_add_right hf y
    (Shahidi.matrix_exists_compact_openAddSubgroup y)).smul
    (Shahidi.intertwiningCharacter m n ψ (Multiplicative.ofAdd y) : ℂ)).congr fun x =>
      (Shahidi.jacquetIntegrand_rightTranslate_intertwiningUnipotent ψ m n ℓ f y x).symm

/-- Exchanged unipotent diagonal blocks act on Levi-stable Jacquet integrals by the scalar of
a left-covariance law of the inducing function. -/
theorem actionJacquet_exchangedDiagonal [IsTopologicalGroup G]
    [ContinuousConstSMul G (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)]
    (hconj : ContainsUnipotentConjugations (F := F) m n G)
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (ℓ : V →ₗ[ℂ] ℂ) (μ : Measure Mat)
    [μ.IsAddHaarMeasure] (u₁ : upperUnipotent (m + 1) F.Carrier)
    (u₂ : upperUnipotent (n + 1) F.Carrier) (w z : ℂ)
    (f : GeneralLinear (m + 1 + (n + 1)) F.Carrier → V)
    (hcov : ∀ g, ℓ (f (blockSum (u₁.val, u₂.val) * g)) = w * ℓ (f g))
    (hf : HasActionStableIntegral G μ (Shahidi.jacquetIntegrand m n ψ ℓ f) z) :
    HasActionStableIntegral G μ
      (Shahidi.jacquetIntegrand m n ψ ℓ
        (fun g => f (g * Shahidi.swapRank (m + 1) (n + 1) F.Carrier
          (blockSum (u₂.val, u₁.val))))) (w * z) := by
  obtain ⟨hmap, hpt, -⟩ := Shahidi.jacquetDiagonalCovariance p F F.canonicalTopologicalData V
    ψ m n ℓ μ u₁ u₂ w f hcov
  obtain ⟨g₀, hg₀⟩ := hconj u₁ u₂
  have hfun : (fun x : Mat => g₀ • x) = Shahidi.rectangularConj u₂.val u₁.val := funext hg₀
  have hemb : MeasurableEmbedding fun x : Mat => g₀ • x := by
    rw [hfun]
    exact (Shahidi.rectangularConj u₂.val u₁.val).measurableEmbedding
  have he : MeasurePreserving (fun x : Mat => g₀ • x) μ μ := by
    rw [hfun]
    exact ⟨(Shahidi.rectangularConj u₂.val u₁.val).measurable, hmap⟩
  refine ((HasActionStableIntegral.comp_smul hf g₀ hemb he).smul w).congr fun x => ?_
  rw [hpt x]
  change w * Shahidi.jacquetIntegrand m n ψ ℓ f (g₀ • x) = _
  rw [hg₀]

/-- The Levi-stable two-block scalar Jacquet integral built from factor Whittaker functionals
transforms by the standard character under every upper-unipotent right translation. -/
theorem twoBlockActionJacquet_rightTranslate [IsTopologicalGroup G]
    [ContinuousConstSMul G (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)]
    (hconj : ContainsUnipotentConjugations (F := F) m n G)
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (hℓ₁ : ℓ₁ ∈ glFunctionals ψ m π₁)
    (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (hℓ₂ : ℓ₂ ∈ glFunctionals ψ n π₂)
    (μ : Measure Mat) [μ.IsAddHaarMeasure]
    (f : TwoBlockInducedCarrier F m n π₁ π₂)
    (u : upperUnipotent (m + 1 + (n + 1)) F.Carrier) (z : ℂ)
    (hf : HasActionStableIntegral G μ
      (Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₁ ℓ₂)
        (twoBlockEval F m n π₁ π₂ f)) z) :
    HasActionStableIntegral G μ
      (Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₁ ℓ₂)
        (twoBlockEval F m n π₁ π₂ (twoBlockInduced F m n π₁ π₂ u.val f)))
      ((standardCharacter ψ (m + 1 + n) u : ℂ) * z) := by
  let := F.canonicalTopologicalData.generalLinearTopologicalGroup (m + 1 + (n + 1))
  obtain ⟨u₁, u₂, y, hu⟩ :=
    upperUnipotent_exchanged_factorization (Nat.succ_pos m) (Nat.succ_pos n) u
  let ℓ := Shahidi.pairFunctional ℓ₁ ℓ₂
  let zc := (standardCharacter ψ m u₁ : ℂ) * (standardCharacter ψ n u₂ : ℂ)
  let d := Shahidi.swapRank (m + 1) (n + 1) F.Carrier (blockSum (u₂.val, u₁.val))
  let fN := twoBlockInduced F m n π₁ π₂
    (Shahidi.intertwiningUnipotent (m + 1) (n + 1) F.Carrier y) f
  have hN : HasActionStableIntegral G μ
      (Shahidi.jacquetIntegrand m n ψ ℓ (twoBlockEval F m n π₁ π₂ fN))
      ((Shahidi.intertwiningCharacter m n ψ (Multiplicative.ofAdd y) : ℂ) * z) :=
    actionJacquet_rightTranslate_intertwiningUnipotent ℓ μ hf y
  have hcov := twoBlockInducingWhittakerCovariance p F ψ m n π₁ π₂
    ℓ₁ hℓ₁ ℓ₂ hℓ₂ fN u₁ u₂
  have hd := actionJacquet_exchangedDiagonal hconj ℓ μ u₁ u₂ zc _
    (twoBlockEval F m n π₁ π₂ fN) hcov hN
  have hfull :
      (fun g => twoBlockEval F m n π₁ π₂ fN (g * d)) =
        twoBlockEval F m n π₁ π₂ (twoBlockInduced F m n π₁ π₂ u.val f) := by
    funext g
    change twoBlockEval F m n π₁ π₂ f
      ((g * d) * Shahidi.intertwiningUnipotent (m + 1) (n + 1) F.Carrier y) =
        twoBlockEval F m n π₁ π₂ f (g * u.val)
    rw [mul_assoc, ← hu]
  change HasActionStableIntegral G μ (Shahidi.jacquetIntegrand m n ψ ℓ
    (fun g => twoBlockEval F m n π₁ π₂ fN (g * d))) _ at hd
  rw [hfull] at hd
  convert hd using 1
  rw [← mul_assoc]
  congr 1
  let du : upperUnipotent (m + 1 + (n + 1)) F.Carrier :=
    ⟨d, Shahidi.swapRank_mem_upperUnipotent _ _ _
      (blockSum_mem_upperUnipotent u₂ u₁)⟩
  let ny := Shahidi.intertwiningToUnipotent (m + 1) (n + 1) F.Carrier
    (Multiplicative.ofAdd y)
  have hu' : u = du * ny := Subtype.ext hu
  rw [hu', map_mul, Units.val_mul]
  rw [standardCharacter_exchanged_blockSum]
  rfl

set_option maxHeartbeats 1000000 in
/-- Let `J` be a Whittaker functional on the two-block induction which agrees with the
scalar Jacquet integral on cell vectors. If the Whittaker functionals of the induction form a
line and the factor functionals are nonzero, then every Jacquet integral stabilized relative
to `G` is the value of `J`. -/
theorem actionJacquet_eq_of_cell [IsTopologicalGroup G]
    [ContinuousConstSMul G (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)]
    (hdir : CompactOpenDirected G) (hhull : HasStableHulls G Mat)
    (hG : ∃ Γ : OpenSubgroup G, IsCompact (Γ : Set G))
    (hconj : ContainsUnipotentConjugations (F := F) m n G)
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (hW : RankinSelberg.IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (twoBlockInduced F m n π₁ π₂))
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (hℓ₁ : ℓ₁ ∈ glFunctionals ψ m π₁)
    (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (hℓ₂ : ℓ₂ ∈ glFunctionals ψ n π₂) (hℓ₁0 : ℓ₁ ≠ 0) (hℓ₂0 : ℓ₂ ≠ 0)
    (μ : Measure Mat) [μ.IsAddHaarMeasure]
    (J : glFunctionals ψ (m + 1 + n) (twoBlockInduced F m n π₁ π₂))
    (hJ : ∀ f : twoBlockCellSubmodule F m n π₁ π₂, J.val f.val =
      ∫ X, Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₁ ℓ₂)
        (twoBlockEval F m n π₁ π₂ f.val) X ∂μ)
    {f : TwoBlockInducedCarrier F m n π₁ π₂} {w : ℂ}
    (hf : HasActionStableIntegral G μ
      (Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₁ ℓ₂)
        (twoBlockEval F m n π₁ π₂ f)) w) :
    w = J.val f := by
  let := F.canonicalTopologicalData.generalLinearTopologicalGroup (m + 1 + (n + 1))
  let := F.canonicalTopologicalData.upperUnipotentNonarchimedean (m + 1 + (n + 1))
  let r := m + 1 + (n + 1)
  let U := upperUnipotent r F.Carrier
  let θ := standardCharacter ψ (m + 1 + n)
  let ρ := twoBlockInduced F m n π₁ π₂
  let ℓ := Shahidi.pairFunctional ℓ₁ ℓ₂
  have hρ : IsSmooth ρ :=
    F.canonicalTopologicalData.isSmooth_normalizedProductInduced (twoBlockShape m n)
      (Shahidi.pairFamily π₁ π₂)
  have hθ : IsOpen (θ.ker : Set U) := isOpen_ker_of_continuous_complex_character θ
    (standardCharacterContinuous ψ (m + 1 + n)).continuous
  let H : TwoBlockInducedCarrier F m n π₁ π₂ → ℂ → Prop := fun v z =>
    HasActionStableIntegral G μ (Shahidi.jacquetIntegrand m n ψ ℓ (twoBlockEval F m n π₁ π₂ v)) z
  have hunique : ∀ v z w, H v z → H v w → z = w := fun _ _ _ h h' =>
    HasActionStableIntegral.unique_of_hulls hdir hhull h h'
  have hadd : ∀ v w z z', H v z → H w z' → H (v + w) (z + z') := by
    intro v w z z' hv hw
    have h := HasActionStableIntegral.add_of_directed hdir hv hw
    change HasActionStableIntegral G μ (Shahidi.jacquetIntegrand m n ψ ℓ
      (twoBlockEval F m n π₁ π₂ v + twoBlockEval F m n π₁ π₂ w)) (z + z')
    rwa [map_add]
  have hsmul : ∀ (c : ℂ) v z, H v z → H (c • v) (c * z) := by
    intro c v z hv
    have h := HasActionStableIntegral.smul hv c
    change HasActionStableIntegral G μ (Shahidi.jacquetIntegrand m n ψ ℓ
      (c • twoBlockEval F m n π₁ π₂ v)) (c * z)
    rwa [map_smul]
  have hcov : ∀ (u : U) v z, H v z → H (ρ u v) (θ u * z) := fun u v z hv =>
    twoBlockActionJacquet_rightTranslate hconj ℓ₁ hℓ₁ ℓ₂ hℓ₂ μ v u z hv
  let V' := twoBlockCellSubmodule F m n π₁ π₂
  have hV' : ∀ (u : U) v, v ∈ V' → ρ u v ∈ V' := fun u v hv =>
    twoBlockCellUnipotentStability p F m n π₁ π₂ u v hv
  have hV'J : ∀ v ∈ V', H v (J.val v) := by
    intro v hv
    rw [hJ ⟨v, hv⟩]
    exact HasStableIntegral.hasActionStableIntegral hG
      (twoBlockCell_hasJacquetIntegral m n ψ π₁ π₂ ℓ μ ⟨v, hv⟩)
  obtain ⟨f₀, hf₀⟩ :=
    exists_twoBlockCell_integral_eq_one m n ψ π₁ π₂ hπ₁ hπ₂ ℓ₁ ℓ₂ hℓ₁0 hℓ₂0 μ
  have hJf₀ : J.val f₀.val = 1 := (hJ f₀).trans hf₀
  have htop : relations ρ U θ ⊔ V' = ⊤ := by
    obtain ⟨e⟩ := hW.2.2
    have hJ0 : J.val ≠ 0 := fun h0 => by
      rw [h0, LinearMap.zero_apply] at hJf₀
      exact zero_ne_one hJf₀
    have hker := functionalKernel_le_relations ρ e J hJ0
    refine eq_top_iff.mpr fun v _ => ?_
    rw [← sub_add_cancel v (J.val v • f₀.val)]
    refine Submodule.add_mem_sup (hker ?_) (V'.smul_mem _ f₀.property)
    rw [LinearMap.mem_ker, map_sub, map_smul, hJf₀, smul_eq_mul, mul_one, sub_self]
  exact eq_of_characterAverage_value hρ hθ (unipotentExhaustion F r)
    (isCompact_unipotentExhaustion F r) (monotone_unipotentExhaustion F r)
    (exists_mem_unipotentExhaustion F r) H hunique hadd hsmul hcov J V' hV' hV'J htop hf

end Langlands.NormalizedIntertwining
