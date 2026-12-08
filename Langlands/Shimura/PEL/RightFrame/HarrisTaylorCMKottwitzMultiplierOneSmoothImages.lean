import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzMultiplierOneLie
import Langlands.Shimura.Unitary.HarrisUnitarySmoothIntertwiner
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Smooth images of compact-finite vectors in multiplier-one representations -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField MeasureTheory
open Langlands.Archimedean Langlands.QuotientIntegration
open Langlands.TraceFormula.IsotypicTrace
open scoped Classical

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
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "U" => normOneMultiplierOne D.rationalInvolution
local notation "I" => E →+* ℝ
local notation "Gᵤ" => HarrisUnitaryGroup n (E →+* ℝ) C.distinguished
local notation "K" => harrisUnitaryCompact n (E →+* ℝ) C.distinguished
local notation "e" => harrisNormOneMultiplierOneChart D C

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  (β : HarrisUnitaryGroup n (E →+* ℝ) C.distinguished →* (X →L[ℂ] X))

local notation "βK" => (linearRepresentation β).comp
  (harrisUnitaryCompact n (E →+* ℝ) C.distinguished).subtype

/-- Every bounded intertwiner to a compact quotient sends compact-finite
vectors to classes with smooth representatives. -/
def HasMultiplierOneSmoothImages : Prop :=
  ∀ (Δ : Subgroup Gᵤ) [DiscreteTopology Δ] [CompactSpace (LeftQuotient Δ)]
    (L : HarrisUnitaryQuotientL2 n I C.distinguished Δ)
    (T : X →L[ℂ] Lp ℂ 2 L.measure),
    (∀ g x, T (β g x) = L.rightAction g (T x)) →
    ∀ x : X, FiniteVectors.IsFiniteVector βK x →
      ∃ f : harrisUnitarySmoothQuotient n I C.distinguished Δ, L.smoothEmbedding f = T x

variable [CompleteSpace X]
  (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))
  [T2Space (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]

local notation "V" => Lp ℂ 2 ν
local notation "αU" => quotientMultiplierOneAction D.rationalInvolution μH ν hν

set_option maxHeartbeats 1000000 in
/-- Smoothness in every local compact quotient model follows from the
irreducible subspace's isometric realization in one such quotient. -/
theorem hasMultiplierOneSmoothImages_of_levelFixed (hJ : IsCompact (J : Set Gf))
    (hβ : ∀ g x y, inner ℂ (β g x) (β g y) = inner ℂ x y)
    (hIrr : IsTopologicallyIrreducible β)
    (S : X →ₗᵢ[ℂ] V)
    (hS : ∀ (a : (U).toSubgroup) (x : X), S (β (e a) x) = αU a (S x))
    (hSJ : ∀ x : X, S x ∈ quotientLevelFixed σ μH ν hν J.toSubgroup) :
    HasMultiplierOneSmoothImages D C β := by
  intro Δ' _ _ L' T hT x hx
  obtain ⟨Δ, hΔ, hcomp, L, H, hc, h₀, hHi, hHirr, u, hu⟩ :=
    exists_multiplierOneUnitaryModel D C μH ν hν J β hJ hβ hIrr S hS hSJ
  let : DiscreteTopology Δ := hΔ
  let : CompactSpace (LeftQuotient Δ) := hcomp
  let : CompleteSpace H := hc.completeSpace_coe
  let r := constituentAction L H hHi
  let rK : Representation ℂ K H := (linearRepresentation r).comp (K).subtype
  let uk : Representation.IntertwiningMap βK rK :=
    ⟨u.toLinearEquiv.toLinearMap, fun k => LinearMap.ext (fun v => Subtype.ext (hu k v))⟩
  have hux : u x ∈ kFiniteVectors (linearRepresentation r) K := hx.map uk
  obtain ⟨f, hf⟩ := mem_range_constituentClass L H hHi h₀ hHirr
    (harrisUnitarySmoothDifferential Δ) (isHarrisUnitarySmoothQuotientDifferential Δ)
    D.rank_gt_one (u x) hux
  have hf' : L.smoothEmbedding f.val = (u x : Lp ℂ 2 L.measure) := congrArg Subtype.val hf
  let R := T.comp (u.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp H.orthogonalProjectionOnto)
  have hR (g : Gᵤ) (v : Lp ℂ 2 L.measure) : R (L.rightAction g v) = L'.rightAction g (R v) := by
    have hp : H.orthogonalProjectionOnto (L.rightAction g v) = r g (H.orthogonalProjectionOnto v) :=
      Subtype.ext (starProjection_commutes_of_invariant L.rightAction H hc hHi L.inner_preserving g v)
    have hu' (z : H) : u.symm (r g z) = β g (u.symm z) := by
      apply u.injective
      exact (u.apply_symm_apply _).trans
        ((congrArg (r g) (u.apply_symm_apply z).symm).trans
          (Subtype.ext (hu g (u.symm z))).symm)
    change T (u.symm (H.orthogonalProjectionOnto (L.rightAction g v))) =
      L'.rightAction g (T (u.symm (H.orthogonalProjectionOnto v)))
    exact (congrArg (fun z : H => T (u.symm z)) hp).trans
      ((congrArg T (hu' _)).trans (hT g _))
  refine ⟨harrisUnitarySmoothIntertwiner L L' R hR f.val, ?_⟩
  calc
    _ = R (L.smoothEmbedding f.val) := smoothEmbedding_harrisUnitarySmoothIntertwiner L L' R hR _
    _ = R (u x) := congrArg R hf'
    _ = T (u.symm (u x)) := congrArg (fun z : H => T (u.symm z))
      (H.orthogonalProjectionOnto_mem_subspace_eq_self (u x))
    _ = T x := congrArg T (u.symm_apply_apply x)

section Orthogonal

variable (W : Submodule ℂ X) [CompleteSpace W] [CompleteSpace Wᗮ]
  (hW : ∀ g x, x ∈ W → β g x ∈ W) (hW' : ∀ g x, x ∈ Wᗮ → β g x ∈ Wᗮ)

local notation "rW" => restrictAction β W hW
local notation "rV" => restrictAction β Wᗮ hW'

set_option maxHeartbeats 850000 in
/-- The smooth-image property passes from the two invariant summands
of an orthogonal decomposition to their whole space. -/
theorem hasMultiplierOneSmoothImages_of_orthogonal
    (h₁ : HasMultiplierOneSmoothImages D C rW)
    (h₂ : HasMultiplierOneSmoothImages D C rV) :
    HasMultiplierOneSmoothImages D C β := by
  intro Δ _ _ L T hT x hx
  let b := W.orthogonalDecomposition.toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℂ W Wᗮ)
  have hb (g : Gᵤ) (x : X) : b (β g x) = (rW g (b x).1, rV g (b x).2) := by
    apply b.symm.injective
    have h (z : W × Wᗮ) : b.symm (rW g z.1, rV g z.2) = β g (b.symm z) :=
      (map_add (β g) (z.1 : X) (z.2 : X)).symm
    exact (b.symm_apply_apply _).trans ((h (b x)).trans (congrArg (β g) (b.symm_apply_apply x))).symm
  let p₁ : Representation.IntertwiningMap βK ((linearRepresentation rW).comp (K).subtype) :=
    ⟨(LinearMap.fst ℂ W Wᗮ).comp b.toLinearEquiv.toLinearMap,
      fun k => LinearMap.ext (fun v => congrArg Prod.fst (hb k v))⟩
  let p₂ : Representation.IntertwiningMap βK ((linearRepresentation rV).comp (K).subtype) :=
    ⟨(LinearMap.snd ℂ W Wᗮ).comp b.toLinearEquiv.toLinearMap,
      fun k => LinearMap.ext (fun v => congrArg Prod.snd (hb k v))⟩
  obtain ⟨f₁, hf₁⟩ := h₁ Δ L (T.comp W.subtypeL) (fun g z => hT g z) ((b x).1) (hx.map p₁)
  obtain ⟨f₂, hf₂⟩ := h₂ Δ L (T.comp Wᗮ.subtypeL) (fun g z => hT g z) ((b x).2) (hx.map p₂)
  refine ⟨f₁ + f₂, ?_⟩
  have hx' : ((b x).1 : X) + ((b x).2 : X) = x := b.symm_apply_apply x
  exact (L.smoothEmbedding.map_add f₁ f₂).trans
    ((congrArg₂ (· + ·) hf₁ hf₂).trans
      ((T.map_add ((b x).1 : X) ((b x).2 : X)).symm.trans (congrArg T hx')))

end Orthogonal

end Langlands.Shimura.KottwitzGlobal
