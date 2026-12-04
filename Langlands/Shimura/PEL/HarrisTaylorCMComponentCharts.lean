import Langlands.Shimura.PEL.HarrisTaylorCMPositiveDomain

/-! # The norm-one component charts of the Harris CM level -/

noncomputable section

open NumberField _root_.Algebra Set Topology
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A] (U : SmallCMLevel D)

local notation "σ" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished
local notation "j" => AlgebraInvolution.unitaryInclusion
  (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished)
local notation "Gℝ" => HarrisRealGroup n (E →+* ℝ) C.distinguished
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "Γ" => D.rationalInvolution.similitudes
local notation "ιf" => D.rationalInvolution.finiteAdelicDiagonal
local notation "X₁" => HarrisUnitaryDomain n (E →+* ℝ) C.distinguished
local notation "X" => Gℝ ⧸ harrisKInfinity n (E →+* ℝ) C.distinguished
local notation "P" => harrisPositiveSubgroup n (E →+* ℝ) C.distinguished
local notation "Kf" => CompactOpenLevel.subgroup (CompactOpenLevel.inverseOpposite U.obj)

private def cmHarrisChartSetoid : Setoid (Gℝ × Gf) := by
  let : MulAction Γ (Gℝ ⧸ P) := MulAction.compHom _ C.rationalMap
  exact Setoid.comap (fun x : Gℝ × Gf => ((QuotientGroup.mk x.1 : Gℝ ⧸ P), x.2))
    (levelSetoid ιf Kf)

/-- The orbits of the rational group on pairs of positive-multiplier cosets and finite-level
cosets. -/
abbrev CMHarrisChartIndex := Quotient (cmHarrisChartSetoid D C U)

private theorem chartIndex_eq_iff (x y : Gℝ × Gf) :
    (Quotient.mk'' x : CMHarrisChartIndex D C U) = Quotient.mk'' y ↔
      ∃ γ : Γ, ∃ k : Gf, k ∈ Kf ∧
        (QuotientGroup.mk y.1 : Gℝ ⧸ P) = QuotientGroup.mk (C.rationalMap γ * x.1) ∧
        y.2 = ιf γ * x.2 * k := Quotient.eq''

/-- The real representative of a component index. -/
def cmHarrisChartArchimedean (a : CMHarrisChartIndex D C U) : Gℝ := a.out.1

/-- The finite-adelic representative of a component index. -/
def cmHarrisChartFiniteAdelic (a : CMHarrisChartIndex D C U) : Gf := a.out.2

/-- Each component projection from the lattice orbit quotient into the complex level is
injective. -/
theorem cmHarrisComponentProjection_injective (t : Gℝ) (g : Gf) :
    Function.Injective (cmHarrisComponentProjection D C U t g) := by
  intro a b h
  induction a using Quotient.inductionOn with
  | h y =>
    induction b using Quotient.inductionOn with
    | h z =>
      have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
      obtain ⟨γ, k, hk, hr, hf⟩ := (LevelSpace.mk_eq_mk (ι := ιf) Kf _ _).mp h
      change t • harrisUnitaryDomainInclusion z =
        C.rationalMap γ • (t • harrisUnitaryDomainInclusion y) at hr
      change g = ιf γ * g * k at hf
      have hcoset := congrArg (harrisPositiveCoset hn) hr
      rw [harrisPositiveCoset_translate, ← mul_smul, harrisPositiveCoset_translate] at hcoset
      have hpos := QuotientGroup.eq.mp hcoset
      change 0 < ((σ).multiplier (t⁻¹ * (C.rationalMap γ * t))).val at hpos
      have hν : 0 < (D.rationalInvolution.multiplier γ).val := by
        have he : (σ).multiplier (t⁻¹ * (C.rationalMap γ * t)) =
            (σ).multiplier (C.rationalMap γ) := by
          rw [map_mul, map_inv, map_mul, mul_comm ((σ).multiplier (C.rationalMap γ)),
            inv_mul_cancel_left]
        rw [he] at hpos
        rw [C.rationalMap_multiplier] at hpos
        exact_mod_cast (show 0 < ((D.rationalInvolution.multiplier γ).val : ℝ) from hpos)
      have hk' : (g⁻¹ * ιf γ * g) * k = 1 := by
        calc
          _ = g⁻¹ * (ιf γ * g * k) := by simp only [mul_assoc]
          _ = 1 := by rw [← hf, inv_mul_cancel]
      have hg : g⁻¹ * ιf γ * g ∈ Kf := by
        rw [eq_inv_iff_mul_eq_one.mpr hk']
        exact (Kf).inv_mem hk
      let γ' : cmHarrisRationalComponentGroup D U g :=
        ⟨γ, (mem_cmHarrisRationalComponentGroup D U g γ).mpr
          ⟨hg, cmHarris_component_multiplier_eq_one D U g γ hg hν⟩⟩
      let δ : cmHarrisComponentLattice D C U t g := ⟨cmHarrisRealComponentMap D C U t g γ',
        ⟨γ', rfl⟩⟩
      have hz : z = δ • y := by
        apply harrisUnitaryDomainInclusion_injective
        change harrisUnitaryDomainInclusion z = harrisUnitaryDomainInclusion (δ.val • y)
        rw [harrisUnitaryDomainInclusion_smul, cmHarrisRealComponentMap_inclusion]
        calc
          harrisUnitaryDomainInclusion z = t⁻¹ • (t • harrisUnitaryDomainInclusion z) := by simp
          _ = (t⁻¹ * C.rationalMap γ * t) • harrisUnitaryDomainInclusion y := by
            rw [hr, mul_smul, mul_smul]
      exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨δ⁻¹, by rw [hz]; exact inv_smul_smul δ y⟩)

private theorem isOpenMap_cmHarrisComplexProjection :
    IsOpenMap (cmHarrisComplexProjection D C U) := by
  let p := cmHarrisComplexProjection D C U
  let h (γ : Γ) (k : Gf) : X × Gf → X × Gf :=
    fun x => (C.rationalMap γ • x.1, ιf γ * x.2 * k)
  have he (s : Set (X × Gf)) : p ⁻¹' (p '' s) = ⋃ (γ : Γ) (k : Kf), h γ k '' s := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨γ, k, hk, hr, hf⟩ := (LevelSpace.mk_eq_mk (ι := ιf) Kf y x).mp hyx
      exact mem_iUnion.mpr ⟨γ, mem_iUnion.mpr ⟨⟨k, hk⟩, y, hy, Prod.ext hr.symm hf.symm⟩⟩
    · intro hx
      obtain ⟨γ, hx⟩ := mem_iUnion.mp hx
      obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.mp hx
      exact ⟨y, hy, (LevelSpace.mk_eq_mk (ι := ιf) Kf _ _).mpr
        ⟨γ, k, k.property, rfl, rfl⟩⟩
  intro s hs
  apply (isQuotientMap_quotient_mk' (s := (levelSetoid ιf Kf : Setoid (C.Domain × Gf)))).isOpen_preimage.mp
  change IsOpen (p ⁻¹' (p '' s))
  rw [he]
  refine isOpen_iUnion fun γ => isOpen_iUnion fun k => ?_
  let e := (Homeomorph.smul (C.rationalMap γ) : X ≃ₜ X).prodCongr
    ((Homeomorph.mulLeft (ιf γ)).trans (Homeomorph.mulRight (k : Gf)))
  exact e.isOpenMap _ hs

/-- The chart maps are open, using the openness of the finite-adelic level. -/
theorem isOpenMap_cmHarrisComponentProjection (t : Gℝ) (g : Gf) :
    IsOpenMap (cmHarrisComponentProjection D C U t g) := by
  intro s hs
  let q : X₁ → CMHarrisComponentQuotient D C U t g := Quotient.mk''
  let f : X₁ → X := fun y => t • harrisUnitaryDomainInclusion y
  let r : Set Gf := (fun k => g * k) '' (Kf : Set Gf)
  let p := cmHarrisComplexProjection D C U
  have hf : IsOpenMap f := (Homeomorph.smul t : X ≃ₜ X).isOpenMap.comp
    (isOpenMap_harrisUnitaryDomainInclusion (Nat.zero_lt_of_lt C.rank_gt_one))
  have hr : IsOpen r := (Homeomorph.mulLeft g).isOpenMap _
    (CompactOpenLevel.inverseOpposite U.obj).openSubgroup.isOpen
  have he : cmHarrisComponentProjection D C U t g '' s = p '' ((f '' (q ⁻¹' s)) ×ˢ r) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, rfl⟩ := Quotient.exists_rep z
      have hg : g ∈ r := ⟨1, (Kf).one_mem, mul_one _⟩
      exact ⟨(f y, g), ⟨⟨y, hz, rfl⟩, hg⟩, rfl⟩
    · rintro ⟨⟨_, _⟩, ⟨⟨y, hy, rfl⟩, ⟨k, hk, rfl⟩⟩, rfl⟩
      refine ⟨q y, hy, (LevelSpace.mk_eq_mk (ι := ιf) Kf _ _).mpr ?_⟩
      exact ⟨1, k, hk, (one_smul Γ _).symm, by rw [map_one, one_mul]⟩
  rw [he]
  exact isOpenMap_cmHarrisComplexProjection D C U _
    ((hf _ (hs.preimage continuous_quotient_mk')).prod hr)

local notation "Arch" => cmHarrisChartArchimedean D C U
local notation "FinAd" => cmHarrisChartFiniteAdelic D C U
local notation "ChartSource" => (Σ a : CMHarrisChartIndex D C U,
  CMHarrisComponentQuotient D C U (Arch a) (FinAd a))

private def cmHarrisChartMap (p : ChartSource) : cmHarrisComplexPoints D C U :=
  cmHarrisComponentProjection D C U (Arch p.1) (FinAd p.1) p.2

private theorem cmHarrisChartMap_bijective : Function.Bijective (cmHarrisChartMap D C U) := by
  have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
  constructor
  · rintro ⟨a, qa⟩ ⟨b, qb⟩ h
    have e : a = b := by
      obtain ⟨y, rfl⟩ := Quotient.exists_rep qa
      obtain ⟨z, rfl⟩ := Quotient.exists_rep qb
      obtain ⟨γ, k, hk, hr, hf⟩ := (LevelSpace.mk_eq_mk (ι := ιf) Kf _ _).mp h
      change Arch b • harrisUnitaryDomainInclusion z =
        C.rationalMap γ • (Arch a • harrisUnitaryDomainInclusion y) at hr
      have hc := congrArg (harrisPositiveCoset hn) hr
      rw [harrisPositiveCoset_translate, ← mul_smul, harrisPositiveCoset_translate] at hc
      rw [← Quotient.out_eq' a, ← Quotient.out_eq' b]
      exact (chartIndex_eq_iff D C U _ _).mpr ⟨γ, k, hk, hc, hf⟩
    subst b
    exact congrArg (Sigma.mk a) (cmHarrisComponentProjection_injective D C U _ _ h)
  · intro s
    obtain ⟨⟨x, g⟩, rfl⟩ := Quotient.exists_rep s
    induction x using QuotientGroup.induction_on with
    | H t =>
      let a : CMHarrisChartIndex D C U := Quotient.mk'' (t, g)
      have ha : (Quotient.mk'' a.out : CMHarrisChartIndex D C U) = Quotient.mk'' (t, g) :=
        Quotient.out_eq' a
      obtain ⟨γ, k, hk, hr, hf⟩ := (chartIndex_eq_iff D C U _ _).mp ha
      change (QuotientGroup.mk t : Gℝ ⧸ P) = QuotientGroup.mk (C.rationalMap γ * Arch a) at hr
      have hr' : harrisPositiveCoset hn (QuotientGroup.mk t : X) =
          QuotientGroup.mk (C.rationalMap γ * Arch a) := hr
      obtain ⟨y, hy⟩ := exists_harrisUnitaryDomain_translate hn (C.rationalMap γ * Arch a) hr'
      refine ⟨⟨a, Quotient.mk'' y⟩, (LevelSpace.mk_eq_mk (ι := ιf) Kf _ _).mpr ?_⟩
      refine ⟨γ, k, hk, ?_, hf⟩
      change (QuotientGroup.mk t : X) =
        C.rationalMap γ • (Arch a • harrisUnitaryDomainInclusion y)
      rw [← hy, mul_smul]

/-- The homeomorphism from the disjoint sum of orbit quotients onto the actual complex level. -/
def cmHarrisComponentChart : ChartSource ≃ₜ cmHarrisComplexPoints D C U :=
  (Equiv.ofBijective (cmHarrisChartMap D C U)
      (cmHarrisChartMap_bijective D C U)).toHomeomorphOfContinuousOpen
    (continuous_sigma_iff.mpr fun a => continuous_cmHarrisComponentProjection D C U _ _)
    (by
      intro s hs
      have he : cmHarrisChartMap D C U '' s =
          ⋃ a, cmHarrisComponentProjection D C U (Arch a) (FinAd a) ''
            (Sigma.mk (β := fun a => CMHarrisComponentQuotient D C U (Arch a) (FinAd a)) a ⁻¹'
              s) := by
        ext x
        constructor
        · rintro ⟨⟨a, q⟩, hq, rfl⟩
          exact mem_iUnion.mpr ⟨a, q, hq, rfl⟩
        · intro hx
          obtain ⟨a, q, hq, rfl⟩ := mem_iUnion.mp hx
          exact ⟨⟨a, q⟩, hq, rfl⟩
      show IsOpen (cmHarrisChartMap D C U '' s)
      rw [he]
      exact isOpen_iUnion fun a => isOpenMap_cmHarrisComponentProjection D C U _ _ _
        (isOpen_sigma_iff.mp hs a))

@[simp]
theorem cmHarrisComponentChart_apply (a : CMHarrisChartIndex D C U)
    (q : CMHarrisComponentQuotient D C U (Arch a) (FinAd a)) :
    cmHarrisComponentChart D C U ⟨a, q⟩ =
      cmHarrisComponentProjection D C U (Arch a) (FinAd a) q := rfl

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
