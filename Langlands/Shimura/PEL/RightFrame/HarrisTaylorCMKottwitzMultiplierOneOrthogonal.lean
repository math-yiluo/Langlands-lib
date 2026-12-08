import Langlands.Representation.Archimedean.GKModuleProduct
import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzMultiplierOneLie
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # The differential on two orthogonal multiplier-one constituents -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Archimedean

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ K V) (σ : Representation ℂ K W)

private theorem finiteVector_prod_iff (z : V × W) :
    FiniteVectors.IsFiniteVector (ρ.prod σ) z ↔
      FiniteVectors.IsFiniteVector ρ z.1 ∧ FiniteVectors.IsFiniteVector σ z.2 := by
  let fst : (ρ.prod σ).IntertwiningMap ρ := ⟨LinearMap.fst ℂ V W, fun _ => rfl⟩
  let snd : (ρ.prod σ).IntertwiningMap σ := ⟨LinearMap.snd ℂ V W, fun _ => rfl⟩
  refine ⟨fun h => ⟨h.map fst, h.map snd⟩, fun h => ?_⟩
  exact finiteVector_prod h.1 h.2

/-- Finite vectors for a product action are the product of the finite-vector spaces. -/
def finiteVectorProdEquiv : (FiniteVectors.subrepresentation (ρ.prod σ)).toSubmodule ≃ₗ[ℂ]
    (FiniteVectors.subrepresentation ρ).toSubmodule × (FiniteVectors.subrepresentation σ).toSubmodule :=
  (LinearEquiv.ofEq _ _ (by
    ext z
    exact finiteVector_prod_iff ρ σ z)).trans (Submodule.prodEquiv _ _)

end Langlands.Archimedean

namespace Langlands.Shimura.KottwitzGlobal

open NumberField
open Langlands.Archimedean Langlands.TraceFormula.IsotypicTrace
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

private local instance : Fintype (E →+* ℝ) := Fintype.ofFinite _

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  (β : HarrisUnitaryGroup n (E →+* ℝ) C.distinguished →* (X →L[ℂ] X))
  (W : Submodule ℂ X) [CompleteSpace W] [CompleteSpace Wᗮ]
  (hW : ∀ g x, x ∈ W → β g x ∈ W) (hW' : ∀ g x, x ∈ Wᗮ → β g x ∈ Wᗮ)

local notation "K" => harrisUnitaryCompact n (E →+* ℝ) C.distinguished
local notation "βW" => restrictAction β W hW
local notation "βV" => restrictAction β Wᗮ hW'
local notation "compact(" R ")" => (linearRepresentation R).comp
  (harrisUnitaryCompact n (E →+* ℝ) C.distinguished).subtype
local notation "finite(" R ")" => (FiniteVectors.subrepresentation (compact(R))).toSubmodule

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [CompleteSpace X] [CompleteSpace Wᗮ] in
set_option maxHeartbeats 850000 in
/-- The two differentiated actions on an orthogonal splitting combine
to a differential on the full compact-finite space. -/
theorem hasMultiplierOneDifferential_of_orthogonal
    (h₁ : HasMultiplierOneDifferential D C βW)
    (h₂ : HasMultiplierOneDifferential D C βV) :
    HasMultiplierOneDifferential D C β := by
  obtain ⟨πW, hadmW, hGKW, hdW⟩ := h₁
  obtain ⟨πV, hadmV, hGKV, hdV⟩ := h₂
  let b := W.orthogonalDecomposition.toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℂ W Wᗮ)
  have hb (g : HarrisUnitaryGroup n (E →+* ℝ) C.distinguished) (z : W × Wᗮ) :
      b.symm (βW g z.1, βV g z.2) = β g (b.symm z) := by
    change β g z.1 + β g z.2 = β g ((z.1 : X) + z.2)
    exact (map_add (β g) _ _).symm
  let κ := Representation.prod compact(βW) compact(βV)
  have hb' (k : K) (x : X) : b (compact(β) k x) =
      κ k (b x) := by
    apply b.symm.injective
    exact (b.symm_apply_apply _).trans ((hb k (b x)).trans
      (congrArg (β k) (b.symm_apply_apply x))).symm
  let f := (FiniteVectors.linearEquivOfIntertwines b.toLinearEquiv hb').trans
    (Langlands.Archimedean.finiteVectorProdEquiv compact(βW) compact(βV))
  have hfc (v : finite(β)) : b (v : X) = ((f v).1.val, (f v).2.val) := rfl
  let κfin := Representation.prod (FiniteVectors.representation compact(βW))
    (FiniteVectors.representation compact(βV))
  have hf (k : K) (v : finite(βW) × finite(βV)) :
      f.symm (κfin k v) =
      (FiniteVectors.subrepresentation compact(β)).toRepresentation k (f.symm v) := by
    apply Subtype.ext
    apply b.injective
    have hv := (hfc (f.symm v)).trans (congrArg (fun z : finite(βW) × finite(βV) =>
      (z.1.val, z.2.val)) (f.apply_symm_apply v))
    have hkv := (hfc (f.symm (κfin k v))).trans
      (congrArg (fun z : finite(βW) × finite(βV) => (z.1.val, z.2.val)) (f.apply_symm_apply _))
    exact hkv.trans ((hb' k (f.symm v : finite(β))).trans
      (congrArg (κ k) hv)).symm
  let π := f.symm.lieConj.toLieHom.comp (gkProductLie πW πV)
  have hadm : IsAdmissibleGKModule compact(β) :=
    (hadmW.prod hadmV).of_injective
      ⟨b.toLinearEquiv.toLinearMap, fun k => LinearMap.ext (hb' k)⟩ b.injective
  refine ⟨π, hadm, isGKModule_of_linearEquiv f.symm hf (hGKW.prod _ _ _ hGKV), ?_⟩
  intro γ Y hγ v
  let z := f v
  have h := (hdW γ Y hγ z.1).prodMk (hdV γ Y hγ z.2)
  let T := b.symm.toContinuousLinearMap.restrictScalars ℝ
  have h' := T.hasFDerivAt.comp_hasDerivAt 0 h
  convert h' using 1
  · funext t
    change β (γ t) (v : X) = b.symm (βW (γ t) z.1, βV (γ t) z.2)
    exact ((hb (γ t) _).trans
      (congrArg (β (γ t)) ((congrArg b.symm (hfc v)).symm.trans (b.symm_apply_apply _)))).symm
  · let w := gkProductLie πW πV Y z
    change (f.symm w : X) = b.symm (w.1.val, w.2.val)
    apply b.injective
    exact ((hfc (f.symm w)).trans
      (congrArg (fun v : finite(βW) × finite(βV) => (v.1.val, v.2.val))
        (f.apply_symm_apply w))).trans (b.apply_symm_apply _).symm

end Langlands.Shimura.KottwitzGlobal
