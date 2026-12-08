import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRealRestriction
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSmoothRepresentatives
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSummandTensor

/-! # Smooth images of compact-finite vectors at finite level -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField MeasureTheory Set
open Langlands.Archimedean Langlands.Global.LeftCosetSpace Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.TraceFormula.IsotypicTrace Langlands.TraceFormula.L2Factorization
open scoped Classical TensorProduct

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

local notation "σ" => D.rationalInvolution
local notation "G₁" => normOne D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "U" => normOneMultiplierOne D.rationalInvolution
local notation "I" => E →+* ℝ
local notation "K" => harrisUnitaryCompact n (E →+* ℝ) C.distinguished
local notation "e" => harrisNormOneMultiplierOneChart D C
local notation "κ" => ((U).toSubgroup.subtype.comp (e).symm.toMonoidHom).comp (K).subtype

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)
  [T2Space (QuotientPoints D.rationalInvolution)] [LocallyCompactSpace (QuotientPoints D.rationalInvolution)]
  [SecondCountableTopology (QuotientPoints D.rationalInvolution)] [μH.IsHaarMeasure]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]

set_option hygiene false in
local notation "V" => Lp ℂ 2 ν
set_option hygiene false in
local notation "α" => quotientRealAction σ μH ν hν

variable (S : QuotientSpectrum D.rationalInvolution μH ν hν) (P : S.summands)
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))
  (hJ : IsCompact (J : Set (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)))
  (μ₁ : Measure (normOne D.rationalInvolution)) [μ₁.IsHaarMeasure]
  (μf : Measure (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)) [μf.IsHaarMeasure]
  (hvol : μf (J : Set (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)) = 1)
  (hμ : Measure.map (orbitProductCoordinates D.rationalInvolution) (μ₁.prod μf) = μH)
  (W : Submodule ℂ (Lp ℂ 2 ν)) [CompleteSpace W] (hWP : W ≤ P.val)
  (hW : ∀ (a : normOne D.rationalInvolution), ∀ x ∈ W,
    quotientRealAction D.rationalInvolution μH ν hν a x ∈ W)
  (hWirr : ∀ Y : Submodule ℂ (Lp ℂ 2 ν), Y ≤ W → IsClosed (Y : Set (Lp ℂ 2 ν)) →
    (∀ a, ∀ x ∈ Y, quotientRealAction D.rationalInvolution μH ν hν a x ∈ Y) → Y = ⊥ ∨ Y = W)
  (w₀ : W) (hw₀ : ‖w₀‖ = 1)

set_option hygiene false in
local notation "Pj" => (P.val ⊓ quotientLevelFixed σ μH ν hν J.toSubgroup : Submodule ℂ V)
set_option hygiene false in
local notation "M" => multiplicitySpace α Pj W hW
  (inner_quotientRealAction σ μH ν hν) hWirr w₀ hw₀
set_option hygiene false in
local notation "β" => restrictAction α W hW
set_option hygiene false in
local notation "γ" => multiplierOneMatrixAction D C β
set_option hygiene false in
local notation "ρ" => multiplierOneMatrixAction D C (quotientLevelSummandRealAction σ μH ν hν S P J)

include hJ hvol hμ hWP hW hWirr w₀ hw₀ in
set_option maxHeartbeats 1500000 in
/-- The finite-level tensor equivalence carries the smooth-image property of the
irreducible real factor to the whole finite-level summand. -/
theorem hasMultiplierOneSmoothImages_levelSummand
    (hWJ : W ≤ quotientLevelFixed σ μH ν hν J.toSubgroup) :
    HasMultiplierOneSmoothImages D C ρ := by
  have hW₀ : W ≠ ⊥ := by
    intro h
    have hw : w₀.val ∈ (⊥ : Submodule ℂ V) := h ▸ w₀.prop
    have hzero : w₀ = 0 := Subtype.ext (by simpa using hw)
    simp [hzero] at hw₀
  have hβ : ∀ g x y, inner ℂ (β g x) (β g y) = inner ℂ x y :=
    restrictAction_inner α W hW (inner_quotientRealAction σ μH ν hν)
  have hIrr : IsTopologicallyIrreducible β :=
    ⟨Submodule.nontrivial_iff_ne_bot.mpr hW₀, restrictAction_irreducible α W hW hWirr⟩
  have hsm := (multiplierOneMatrixAction_properties D C β μH ν hν J hJ hβ hIrr
    W.subtypeₗᵢ (fun _ _ => rfl) (fun w => hWJ w.prop)).2
  intro Δ _ _ L R hR x hx
  let efin := quotientLevelSummandFiniteTensorEquiv σ μH ν hν S P J hJ μ₁ μf hvol hμ
    W hWP hW hWirr w₀ hw₀ κ
  obtain ⟨z, hz⟩ := efin.surjective ⟨x, hx⟩
  have hxz : (efin z : Pj) = x := congrArg Subtype.val hz
  rw [← hxz]
  let Wfin := (FiniteVectors.subrepresentation ((linearRepresentation β).comp κ)).toSubmodule
  let et := quotientLevelSummandTensorEquiv σ μH ν hν S P J hJ μ₁ μf hvol hμ
    W hWP hW hWirr w₀ hw₀
  let T : Wfin ⊗[ℂ] M →ₗ[ℂ] Lp ℂ 2 L.measure :=
    R.toLinearMap.comp (et.toLinearMap.comp (Wfin.subtype.rTensor M))
  change T z ∈ LinearMap.range L.smoothEmbedding
  clear hz hxz
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ =>
    rw [map_add]
    exact Submodule.add_mem _ h₁ h₂
  | tmul w m =>
    let m' := lift α Pj W hW (inner_quotientRealAction σ μH ν hν) hWirr w₀ hw₀ m
    have hm : (m' : W →L[ℂ] V) ∈ intertwiners α Pj W hW := m'.prop
    let Tm : W →L[ℂ] Pj := (m' : W →L[ℂ] V).codRestrict Pj hm.1
    have hTm (g : HarrisUnitaryGroup n I C.distinguished) (a : W) :
        Tm (γ g a) = ρ g (Tm a) :=
      Subtype.ext (hm.2 ((e).symm g).val a)
    obtain ⟨f, hf⟩ := hsm Δ L (R.comp Tm) (fun g a => by
      change R (Tm (γ g a)) = L.rightAction g (R (Tm a))
      rw [hTm, hR]) w.val w.prop
    refine ⟨f, hf.trans ?_⟩
    change R (Tm w.val) = R (et (Wfin.subtype.rTensor M (w ⊗ₜ m)))
    rw [LinearMap.rTensor_tmul, Submodule.coe_subtype, quotientLevelSummandTensorEquiv_tmul]
    rfl

local notation "Λ" => rationalSubgroup D.rationalInvolution
local notation "Δᵤ" => multiplierOneSliceMatrixSubgroup D C J
local notation "M₀" => multiplierOneSliceMatrixModel D C μH ν hν J
local notation "R₀" => multiplierOneSliceRestriction σ ν J

omit [LocallyCompactSpace (QuotientPoints D.rationalInvolution)]
  [SecondCountableTopology (QuotientPoints D.rationalInvolution)] [μH.IsHaarMeasure] in
include hJ in
set_option maxHeartbeats 1500000 in
/-- The compact-finite part of the level summand has a continuous quotient
representative whose real slices are smooth in matrix unitary coordinates. -/
theorem exists_levelSummand_orbitRepresentatives (hsm : HasMultiplierOneSmoothImages D C ρ)
    (z : Pj)
    (hz : FiniteVectors.IsFiniteVector ((linearRepresentation ρ).comp (K).subtype) z) :
    ∃ (g : C(LeftQuotient Λ, ℂ))
      (f : ∀ (x : Gf) (y : G₁), harrisUnitarySmoothQuotient n I C.distinguished (Δᵤ x y)),
      (g : LeftQuotient Λ → ℂ) =ᵐ[ν] (z.val : LeftQuotient Λ → ℂ) ∧
      ∀ (x : Gf) (y : G₁) (u : U),
        g (mk Λ (y * u.val, x)) = (f x y).val (mk (Δᵤ x y) (e u)) := by
  have hl (x : Gf) (y : G₁) :
      ∃ f : harrisUnitarySmoothQuotient n I C.distinguished (Δᵤ x y),
        (M₀ hJ x y).quotientL2.smoothEmbedding f =
          (M₀ hJ x y).transport (R₀ x y z.val) := by
    let Mx := M₀ hJ x y
    let : DiscreteTopology (Δᵤ x y) := Mx.discrete
    let : CompactSpace (LeftQuotient (Δᵤ x y)) := Mx.compactQuotient
    let T := Mx.transport.toContinuousLinearMap.comp ((R₀ x y).comp (Pj).subtypeL)
    have hT (b : HarrisUnitaryGroup n I C.distinguished) (a : Pj) :
        T (ρ b a) = Mx.quotientL2.rightAction b (T a) := by
      let u := (e).symm b
      change Mx.transport (R₀ x y (quotientMultiplierOneAction σ μH ν hν u a.val)) =
        Mx.quotientL2.rightAction b (Mx.transport (R₀ x y a.val))
      rw [multiplierOneSliceRestriction_intertwines σ μH ν hν J x y]
      exact (Mx.transport_rightRegular hν u (R₀ x y a.val)).trans
        (congrArg (fun c => Mx.quotientL2.rightAction c (Mx.transport (R₀ x y a.val)))
          ((e).apply_symm_apply b))
    exact hsm (Δᵤ x y) Mx.quotientL2 T hT z hz
  choose f hf using hl
  obtain ⟨g, hg, hloc⟩ := exists_continuous_of_multiplierOneSliceRepresentatives
    D C μH ν hν J hJ z.val z.prop.2 f hf
  exact ⟨g, f, hg, hloc⟩

include hJ hvol hμ in
/-- Every finite-level summand has smooth images in the compact matrix models. -/
theorem hasMultiplierOneSmoothImages_quotientLevelSummand :
    HasMultiplierOneSmoothImages D C ρ := by
  by_cases hP : (Pj) = ⊥
  · intro Δ _ _ L R _ x _
    have hx : x.val ∈ (⊥ : Submodule ℂ V) := hP ▸ x.prop
    have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot ℂ).mp hx)
    exact ⟨0, by rw [hx0, map_zero, map_zero]⟩
  · obtain ⟨W', hW'P, hW'₀, hW'c, hW'inv, hW'irr⟩ :=
      exists_irreducible_real_le_summand J hJ μ₁ μf hvol hμ S P hP
    let : CompleteSpace W' := hW'c.completeSpace_coe
    let : Nontrivial W' := Submodule.nontrivial_iff_ne_bot.mpr hW'₀
    obtain ⟨a, ha⟩ := exists_norm_eq W' (c := 1) zero_le_one
    exact hasMultiplierOneSmoothImages_levelSummand D C μH ν hν S P J hJ μ₁ μf hvol hμ W'
      (hW'P.trans inf_le_left) hW'inv hW'irr a ha (hW'P.trans inf_le_right)

end Langlands.Shimura.KottwitzGlobal
