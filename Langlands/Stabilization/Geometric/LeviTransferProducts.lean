import Langlands.Stabilization.Geometric.ProductTransform
import Langlands.Stabilization.Geometric.TransferRowsProof

/-! # Transfer rows for bases realized in the ambient product -/

noncomputable section
set_option autoImplicit false
open Langlands.Global
open scoped Classical

universe u r s t

namespace Langlands.Stabilization.Geometric.DistributionBasis

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    {I : V → Type r} {J : V → Type s}

/-- Realize the two height-domain bases among tensor products on the
ambient group. `X` indexes local tests on that group. The extended local
vectors are written in the ordinary local bases using `row`. -/
structure AmbientProducts (D : DistributionBasis ζ V T) (I : V → Type r) (J : V → Type s) where
  X : V → Type t
  ordinary : ∀ w, I w → X w → ℂ
  independent : ∀ w, LinearIndependent ℂ (ordinary w)
  row : ∀ w, J w → I w →₀ ℂ
  loc : D.Γ ↪ ∀ w, I w
  locE : D.ΔE → ∀ w, J w
  ambient : ∀ p, D.U p →ₗ[ℂ] ((∀ w, X w) → ℂ)
  invariant : ∀ (γ : D.Γ) x, ambient γ.1 (D.A γ.1 γ.2) x =
    ∏ w, ordinary w (loc γ w) (x w)
  extended : ∀ (δ : D.ΔE) x, ambient δ.1 (D.B δ.1 δ.2) x =
    ∏ w, Finsupp.linearCombination ℂ (ordinary w) (row w (locE δ w)) (x w)

namespace AmbientProducts

variable (P : D.AmbientProducts I J)

/-- Prescribe arbitrary values on the local ordinary basis by a linear
functional on the space of all functions of the local test. -/
private def probe (w : V) (z : I w → ℂ) : (P.X w → ℂ) →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ z).comp
    ((Finsupp.linearCombination ℂ (P.ordinary w)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (P.independent w))).choose

private theorem probe_combination (w : V) (z : I w → ℂ) (d : I w →₀ ℂ) :
    P.probe w z (Finsupp.linearCombination ℂ (P.ordinary w) d) =
      Finsupp.linearCombination ℂ z d := by
  let h := (Finsupp.linearCombination ℂ (P.ordinary w)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (P.independent w))
  exact congrArg (Finsupp.linearCombination ℂ z) (DFunLike.congr_fun h.choose_spec d)

private theorem probe_ordinary (w : V) (z : I w → ℂ) (i : I w) :
    P.probe w z (P.ordinary w i) = z i := by
  simpa only [Finsupp.linearCombination_single, one_smul] using
    P.probe_combination w z (Finsupp.single i 1)

private def test (z : ∀ w, I w → ℂ) : ((∀ w, P.X w) → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj fun _ => ()).comp
    (productTransform fun w => LinearMap.pi (fun _ : Unit => P.probe w (z w)))

private theorem test_product (z : ∀ w, I w → ℂ) (g : ∀ w, P.X w → ℂ) :
    P.test z (fun x => ∏ w, g w (x w)) = ∏ w, P.probe w (z w) (g w) := by
  unfold test
  rw [LinearMap.comp_apply, productTransform_prod _ g]
  rfl

/-- Contract the global transfer row against an arbitrary pure tensor of
local values. No surjectivity of the localization of the ordinary basis is needed. -/
theorem contract (δ : D.ΔE) (z : ∀ w, I w → ℂ) :
    (∑ γ ∈ (D.transfer δ).support, D.transfer δ γ * ∏ w, z w (P.loc γ w)) =
      ∏ w, Finsupp.linearCombination ℂ (z w) (P.row w (P.locE δ w)) := by
  let v := fun γ : D.Γ => ∏ w, z w (P.loc γ w)
  let b := (P.test z).comp (P.ambient δ.1)
  have hb : v ∘ (Function.Embedding.sigmaMk δ.1 : D.gamma δ.1 ↪ D.Γ) = b ∘ D.A δ.1 := by
    funext i
    change v ⟨δ.1,i⟩ = P.test z (P.ambient δ.1 (D.A δ.1 i))
    rw [funext (P.invariant ⟨δ.1,i⟩), P.test_product z (fun w => P.ordinary w (P.loc ⟨δ.1,i⟩ w))]
    exact Finset.prod_congr rfl fun w _ => (P.probe_ordinary w _ _).symm
  change Finsupp.linearCombination ℂ v (D.transfer δ) = _
  rw [transfer, Finsupp.linearCombination_embDomain, hb, ← Finsupp.apply_linearCombination,
    Module.Basis.linearCombination_repr]
  change P.test z (P.ambient δ.1 (D.B δ.1 δ.2)) = _
  rw [funext (P.extended δ), P.test_product z
    (fun w => Finsupp.linearCombination ℂ (P.ordinary w) (P.row w (P.locE δ w)))]
  exact Finset.prod_congr rfl fun w _ => P.probe_combination w _ _

/-- Transfer of an invariant test evaluation with given product coordinates. -/
theorem endoscopic (δ : D.ΔE) (f : T.space) (z : ∀ w, I w → ℂ)
    (h : ∀ γ ∈ (D.transfer δ).support, D.invariant γ f = ∏ w, z w (P.loc γ w)) :
    D.endoscopic δ f = ∏ w, Finsupp.linearCombination ℂ (z w) (P.row w (P.locE δ w)) := by
  rw [(transferRows D).2.2.1 δ f, ← P.contract]
  exact Finset.sum_congr rfl fun γ hγ => congrArg (_ * ·) (h γ hγ)

private theorem pick {A : Type*} (x : A) (c : A →₀ ℂ) :
    Finsupp.linearCombination ℂ (fun i => if i = x then (1 : ℂ) else 0) c = c x := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single x]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hx
    simp [Finsupp.notMem_support_iff.mp hx]

/-- The global transfer row has the ambient product coefficients after
extension by zero to all tuples of local indices. -/
theorem row_apply (δ : D.ΔE) (x : ∀ w, I w) :
    Finsupp.embDomain P.loc (D.transfer δ) x =
      ∏ w, P.row w (P.locE δ w) (x w) := by
  rw [← pick x, Finsupp.linearCombination_apply, Finsupp.sum_embDomain, Finsupp.sum]
  let z := fun (w : V) (i : I w) => if i = x w then (1 : ℂ) else 0
  refine Eq.trans ?_ ((P.contract δ z).trans (Finset.prod_congr rfl fun w _ => pick _ _))
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [smul_eq_mul]
  congr 1
  by_cases he : P.loc γ = x
  · simp [he, z]
  · obtain ⟨w, hw⟩ := Function.ne_iff.mp he
    rw [ite_eq_right he]
    exact (Finset.prod_eq_zero (Finset.mem_univ w) (by simp [z, hw])).symm

theorem transfer_apply (δ : D.ΔE) (γ : D.Γ) :
    D.transfer δ γ = ∏ w, P.row w (P.locE δ w) (P.loc γ w) := by
  rw [← P.row_apply, Finsupp.embDomain_apply_self]

/-- All combinations of nonzero local entries actually occur on the
height domain. -/
theorem support (δ : D.ΔE) :
    (D.transfer δ).support.map P.loc =
      Fintype.piFinset (fun w => (P.row w (P.locE δ w)).support) := by
  rw [← Finsupp.support_embDomain]
  ext x
  simp only [Finsupp.mem_support_iff, row_apply, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_const, Fintype.mem_piFinset]

end AmbientProducts

end Langlands.Stabilization.Geometric.DistributionBasis
