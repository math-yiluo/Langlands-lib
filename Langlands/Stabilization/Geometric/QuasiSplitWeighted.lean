import Langlands.Stabilization.Geometric.ParabolicForms
import Langlands.Stabilization.Geometric.TransferRowsProof

/-! # Inversion of the supplementary weighted equations -/

noncomputable section
set_option autoImplicit false
open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

namespace DistributionBasis

section Rows

variable {A B U : Type*} [AddCommGroup U] [Module ℂ U]

/-- Evaluate a finite row on a family of vectors, in particular on a
family of weighted distributions. -/
def evaluateRows (d : B → A →₀ ℂ) : (A → U) →ₗ[ℂ] (B → U) :=
  LinearMap.pi fun b => ∑ a ∈ (d b).support, d b a • LinearMap.proj a

theorem evaluateRows_apply (d : B → A →₀ ℂ) (z : A → U) (b : B) :
    evaluateRows d z b = ∑ a ∈ (d b).support, d b a • z a := by
  simp only [evaluateRows, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply]

theorem evaluateRows_cancel (d : B → A →₀ ℂ) (e : A → B →₀ ℂ)
    (h : ∀ a a', (∑ b ∈ (e a).support, e a b * d b a') = Finsupp.single a (1 : ℂ) a')
    (z : A → U) : evaluateRows e (evaluateRows d z) = z := by
  have he (a : A) : Finsupp.linearCombination ℂ d (e a) = Finsupp.single a (1 : ℂ) := by
    ext a'
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul] using h a a'
  funext a
  have hz := congrArg (Finsupp.linearCombination ℂ z) (he a)
  rw [Finsupp.apply_linearCombination, Finsupp.linearCombination_single, one_smul] at hz
  simpa only [evaluateRows_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Function.comp_apply] using hz

end Rows

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} (D : DistributionBasis ζ V T)

/-- Inversion on the full extended basis over the product of local fields. -/
def weightedTransfer (U : Type*) [AddCommGroup U] [Module ℂ U] :
    (D.Γ → U) ≃ₗ[ℂ] (D.ΔE → U) where
  toLinearMap := evaluateRows D.transfer
  invFun := evaluateRows D.inverse
  left_inv := evaluateRows_cancel D.transfer D.inverse (transferRows D).2.2.2.2.1
  right_inv := evaluateRows_cancel D.inverse D.transfer (transferRows D).2.2.2.2.2

variable {U : Type*} [AddCommGroup U] [Module ℂ U]

theorem weightedTransfer_apply (W : D.Γ → U) (δ : D.ΔE) :
    D.weightedTransfer U W δ = ∑ γ ∈ (D.transfer δ).support, D.transfer δ γ • W γ :=
  evaluateRows_apply D.transfer W δ

theorem weightedTransfer_symm_apply (R : D.ΔE → U) (γ : D.Γ) :
    (D.weightedTransfer U).symm R γ = ∑ δ ∈ (D.inverse γ).support, D.inverse γ δ • R δ :=
  evaluateRows_apply D.inverse R γ

end DistributionBasis

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {TV : GeometricTests ζ V}

namespace LeviTerm

variable (M : LeviTerm.{u,v,w,r} TV)

/-- The supplementary right hand side (6.1), (6.3) on the full extended
basis. It also determines the residual once the proper sum is known. -/
def supplementary (_ : G.toMultipleGroup.IsQuasiSplit) :
    M.basis.ΔE → TV.space →ₗ[ℂ] ℂ := M.basis.weightedTransfer _ M.weighted

theorem supplementary_apply (hq : G.toMultipleGroup.IsQuasiSplit)
    (δ : M.basis.ΔE) (f : TV.space) :
    M.supplementary hq δ f = ∑ γ ∈ (M.basis.transfer δ).support,
      M.basis.transfer δ γ * M.weighted γ f := by
  simp only [supplementary, DistributionBasis.weightedTransfer_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]

/-- Solve (6.2) and (6.3) simultaneously on the extended basis, with
`R` the sum over the proper auxiliary groups. -/
def supplementaryResidual (hq : G.toMultipleGroup.IsQuasiSplit)
    (R : M.basis.ΔE → TV.space →ₗ[ℂ] ℂ) : M.basis.ΔE → TV.space →ₗ[ℂ] ℂ :=
  M.supplementary hq - R

theorem supplementary_unique (hq : G.toMultipleGroup.IsQuasiSplit)
    (R S : M.basis.ΔE → TV.space →ₗ[ℂ] ℂ) (E : M.basis.Γ → TV.space →ₗ[ℂ] ℂ)
    (h₁ : R + S = M.supplementary hq) (h₂ : M.basis.weightedTransfer _ E = R + S) :
    S = M.supplementaryResidual hq R ∧ E = M.weighted := by
  constructor
  · rw [supplementaryResidual, ← h₁, add_sub_cancel_left]
  exact (M.basis.weightedTransfer _).injective (h₂.trans h₁)

/-- Set the endoscopic field by inversion of (6.4) over all the local
indices. The other data of the Levi term are unchanged. -/
def withSupplementary (hq : G.toMultipleGroup.IsQuasiSplit) : LeviTerm.{u,v,w,r} TV :=
  { M with endoscopicWeighted := (M.basis.weightedTransfer _).symm (M.supplementary hq) }

theorem withSupplementary_weighted (hq : G.toMultipleGroup.IsQuasiSplit) :
    (M.withSupplementary hq).endoscopicWeighted = M.weighted :=
  (M.basis.weightedTransfer _).symm_apply_apply _

theorem withSupplementary_eq_iff (hq : G.toMultipleGroup.IsQuasiSplit) :
    M.withSupplementary hq = M ↔
      M.basis.weightedTransfer _ M.endoscopicWeighted = M.supplementary hq := by
  constructor
  · intro he
    have hw (X Y : LeviTerm.{u,v,w,r} TV) (e : X = Y) :
        HEq X.endoscopicWeighted Y.endoscopicWeighted := by subst Y; rfl
    have h : (M.basis.weightedTransfer _).symm (M.supplementary hq) = M.endoscopicWeighted :=
      eq_of_heq (hw _ _ he)
    rw [← h, LinearEquiv.apply_symm_apply]
  · intro h
    unfold withSupplementary
    rw [← h, LinearEquiv.symm_apply_apply]

end LeviTerm

namespace ParabolicTerms

variable (P : ParabolicTerms.{u,v,w,r} TV)

def withSupplementary (hq : G.toMultipleGroup.IsQuasiSplit) : ParabolicTerms.{u,v,w,r} TV :=
  { P with term := fun L => (P.term L).withSupplementary hq }

theorem supplementary_par (hq : G.toMultipleGroup.IsQuasiSplit)
    (hc : ∀ L γ, (P.term L).coefficients.aEnd γ = (P.term L).coefficients.a γ)
    (f : TV.space) : (P.withSupplementary hq).endoscopicPar f = P.invariantPar f := by
  apply Finset.sum_congr rfl
  intro L _
  apply congrArg (P.weylRatio L * ·)
  refine finsum_congr fun γ => ?_
  change (P.term L).coefficients.aEnd γ * ((P.term L).withSupplementary hq).endoscopicWeighted γ f =
    (P.term L).coefficients.a γ * (P.term L).weighted γ f
  exact congrArg₂ (· * ·) (hc L γ)
    (congrArg (fun W : (P.term L).basis.Γ → TV.space →ₗ[ℂ] ℂ => W γ f)
      ((P.term L).withSupplementary_weighted hq))

end ParabolicTerms
end Langlands.Stabilization.Geometric
