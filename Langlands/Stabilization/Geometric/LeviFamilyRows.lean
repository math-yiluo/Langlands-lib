import Langlands.Stabilization.Geometric.LeviFamilySplitting
import Langlands.Stabilization.Geometric.LeviTransferProducts
import Langlands.Stabilization.Geometric.QuasiSplitWeighted
import Langlands.Stabilization.Geometric.ProductDescent

/-! # Inversion of the weighted transfer equations for sums over local Levis -/

noncomputable section
set_option autoImplicit false
open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
  {T : GeometricTests ζ V} {L : V → Type*} [∀ i, Fintype (L i)]
  {I : V → Type*} {J : V → Type*}

namespace DistributionBasis.AmbientProducts

variable {B : DistributionBasis ζ V T} (P : B.AmbientProducts I J)
  (c : (∀ i, L i) → ℂ) (z : ∀ i, L i → I i → ℂ)

/-- The ordinary coordinates of the local Levi sum. -/
def familyValues (γ : B.Γ) : ℂ :=
  LeviFamily.expansion c (fun i l => z i l (P.loc γ i))

/-- The weighted prescription in extended coordinates. Each local row
is evaluated on the local weighted form for the selected Levi. -/
def familyRows (δ : B.ΔE) : ℂ :=
  LeviFamily.expansion c (fun i l =>
    Finsupp.linearCombination ℂ (z i l) (P.row i (P.locE δ i)))

/-- Transfer of the whole sum commutes with expanding into families of local
Levis. This holds on the central height domain. -/
theorem transfer_family :
    B.weightedTransfer ℂ (P.familyValues c z) = P.familyRows c z := by
  funext δ
  rw [weightedTransfer_apply]
  simp only [familyValues, familyRows, LeviFamily.expansion, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← P.contract δ (fun i => z i (l i)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ => mul_left_comm _ _ _

theorem invert_family :
    (B.weightedTransfer ℂ).symm (P.familyRows c z) = P.familyValues c z := by
  rw [← P.transfer_family, LinearEquiv.symm_apply_apply]

/-- Compatibility with an independently given sum in transferred
coordinates at a single datum. Only local equations at contributing
families are required. -/
theorem match_row (δ : B.ΔE) (R : ∀ i, L i → ℂ)
    (h : ∀ l, c l ≠ 0 → ∀ i, R i (l i) =
      Finsupp.linearCombination ℂ (z i (l i)) (P.row i (P.locE δ i))) :
    B.weightedTransfer ℂ (P.familyValues c z) δ = LeviFamily.expansion c R := by
  rw [P.transfer_family]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hc : c l = 0
  · rw [hc, zero_mul, zero_mul]
  exact congrArg (c l * ·) (Finset.prod_congr rfl fun i _ => (h l hc i).symm)

theorem family_unique (E : B.Γ → ℂ)
    (h : B.weightedTransfer ℂ E = P.familyRows c z) : E = P.familyValues c z :=
  (B.weightedTransfer ℂ).injective (h.trans (P.transfer_family c z).symm)

end DistributionBasis.AmbientProducts

namespace ProductEvaluation

variable {H : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {A : Type*} [AddCommGroup A] [Module ℂ A] {X : V → Type*} [∀ i, Nonempty (X i)]
  {p : MultilinearMap ℂ H A} (D : ProductEvaluation p X)
  (c : (∀ i, L i) → ℂ) (z : ∀ i, L i → H i →ₗ[ℂ] ℂ)

/-- A linear form on global tests with a prescribed product expansion.
The extension away from the span of products is arbitrary. -/
def familyForm : A →ₗ[ℂ] ℂ :=
  ∑ l : ∀ i, L i, c l • (D.exists_product_functional (fun i => z i (l i))).choose

omit [NumberField F] in
theorem familyForm_product (f : ∀ i, H i) :
    D.familyForm c z (p f) = LeviFamily.expansion c (fun i l => z i l (f i)) := by
  simp only [familyForm, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LeviFamily.expansion]
  exact Finset.sum_congr rfl fun l _ => congrArg (c l * ·)
    ((D.exists_product_functional (fun i => z i (l i))).choose_spec f)

end ProductEvaluation

namespace LeviTerm

variable (M : LeviTerm.{u,v,w,r} T) (P : M.basis.AmbientProducts I J)
  {H : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {X : V → Type*} [∀ i, Nonempty (X i)] {p : MultilinearMap ℂ H T.space}
  (D : ProductEvaluation p X) (c : (∀ i, L i) → ℂ)
  (W E : ∀ i, L i → I i → H i →ₗ[ℂ] ℂ)

/-- Evaluate the *local* rows on the local distributions, then form the
all-place weighted sum in extended coordinates. -/
def familyPrescription (δ : M.basis.ΔE) : T.space →ₗ[ℂ] ℂ :=
  D.familyForm c fun i l =>
    Finsupp.linearCombination ℂ (W i l) (P.row i (P.locE δ i))

theorem familyPrescription_product (δ : M.basis.ΔE) (f : ∀ i, H i) :
    M.familyPrescription P D c W δ (p f) =
      P.familyRows c (fun i l a => W i l a (f i)) δ := by
  rw [familyPrescription, D.familyForm_product]
  simp only [DistributionBasis.AmbientProducts.familyRows, Finsupp.linearCombination_apply,
    Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]

/-- The invariant form uses ordinary splitting. The endoscopic form is
defined by inversion on the full extended basis. -/
def withFamily : LeviTerm.{u,v,w,r} T :=
  { M with
    weighted := fun γ => D.familyForm c (fun i l => W i l (P.loc γ i))
    endoscopicWeighted := (M.basis.weightedTransfer _).symm (M.familyPrescription P D c E) }

theorem withFamily_invariant (γ : M.basis.Γ) (f : ∀ i, H i) :
    (M.withFamily P D c W E).weighted γ (p f) =
      P.familyValues c (fun i l a => W i l a (f i)) γ :=
  D.familyForm_product c (fun i l => W i l (P.loc γ i)) f

theorem withFamily_endoscopic (γ : M.basis.Γ) (f : ∀ i, H i) :
    (M.withFamily P D c W E).endoscopicWeighted γ (p f) =
      P.familyValues c (fun i l a => E i l a (f i)) γ := by
  change (M.basis.weightedTransfer _).symm (M.familyPrescription P D c E) γ (p f) = _
  rw [← P.invert_family]
  simp only [DistributionBasis.weightedTransfer_symm_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, M.familyPrescription_product]

/-- For an existing form the equations on products suffice. No condition
on a choice of extension off the product span is required. -/
theorem endoscopic_of_rows (f : ∀ i, H i)
    (h : ∀ δ, M.basis.weightedTransfer _ M.endoscopicWeighted δ (p f) =
      P.familyRows c (fun i l a => E i l a (f i)) δ) (γ : M.basis.Γ) :
    M.endoscopicWeighted γ (p f) = P.familyValues c (fun i l a => E i l a (f i)) γ := by
  refine congrFun (P.family_unique c (fun i l a => E i l a (f i))
    (fun x => M.endoscopicWeighted x (p f)) ?_) γ
  funext δ
  simpa only [DistributionBasis.weightedTransfer_apply, LinearMap.sum_apply,
    LinearMap.smul_apply] using h δ

/-- For one ordinary argument it suffices to match the finitely many
extended rows occurring in its inverse expansion. -/
theorem endoscopic_of_support (f : ∀ i, H i) (γ : M.basis.Γ)
    (h : ∀ δ ∈ (M.basis.inverse γ).support,
      M.basis.weightedTransfer _ M.endoscopicWeighted δ (p f) =
        P.familyRows c (fun i l a => E i l a (f i)) δ) :
    M.endoscopicWeighted γ (p f) = P.familyValues c (fun i l a => E i l a (f i)) γ := by
  conv_lhs =>
    rw [← (M.basis.weightedTransfer _).symm_apply_apply M.endoscopicWeighted]
  rw [← P.invert_family]
  simp only [DistributionBasis.weightedTransfer_symm_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun δ hδ => congrArg (M.basis.inverse γ δ • ·) (h δ hδ)

end LeviTerm
end Langlands.Stabilization.Geometric
