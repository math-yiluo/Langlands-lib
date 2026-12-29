import Langlands.LinearAlgebra.Witt.Quadratic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Langlands.LinearAlgebra.OppositeBinarySubforms

/-!
# The Kashiwara–Maslov class

Fintzen–Kaletha, Appendix A.2, Definition A.2.2. The cyclic form and its
class are defined on submodules so that one can use the formula before
proving that a triple consists of Lagrangians.
-/

noncomputable section
namespace Langlands.Witt

universe u

variable {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
  (η : LinearMap.BilinForm k V) (L M N : Submodule k V)

/-- Self-orthogonality, the Lagrangian condition for a symplectic space. -/
def IsLagrangian (η : LinearMap.BilinForm k V) (L : Submodule k V) : Prop :=
  L.orthogonalBilin η = L

theorem IsLagrangian.pair_eq_zero {η : LinearMap.BilinForm k V} {L : Submodule k V}
    (h : IsLagrangian η L) {x y : V} (hx : x ∈ L) (hy : y ∈ L) : η x y = 0 := by
  have hy' : y ∈ L.orthogonalBilin η := h.symm ▸ hy
  exact hy' x hx

/-- The cyclic quadratic form on the external direct sum of three subspaces. -/
def maslovForm : QuadraticForm k (L × M × N) :=
  let p : L × M × N →ₗ[k] V := L.subtype.comp (LinearMap.fst k _ _)
  let q : L × M × N →ₗ[k] V := M.subtype.comp ((LinearMap.fst k _ _).comp (LinearMap.snd k _ _))
  let r : L × M × N →ₗ[k] V := N.subtype.comp ((LinearMap.snd k _ _).comp (LinearMap.snd k _ _))
  LinearMap.BilinMap.toQuadraticMap (η.compl₁₂ p q + η.compl₁₂ q r + η.compl₁₂ r p)

@[simp] theorem maslovForm_apply (x : L × M × N) :
    maslovForm η L M N x = η x.1 x.2.1 + η x.2.1 x.2.2 + η x.2.2 x.1 := rfl

variable [Invertible (2 : k)] [FiniteDimensional k V]

/-- The Witt class of the cyclic form, including its singular cases. -/
def maslov : QW k := classOf (maslovForm η L M N)

/-- Cyclic permutation preserves the class. -/
theorem maslov_cyclic : maslov η L M N = maslov η M N L := by
  let e : (L × M × N) ≃ₗ[k] (M × N × L) :=
    (LinearEquiv.prodComm k L (M × N)).trans (LinearEquiv.prodAssoc k M N L)
  have he : maslovForm η L M N = (maslovForm η M N L).comp e.toLinearMap := by
    ext x
    change maslovForm η L M N x = maslovForm η M N L (x.2.1, x.2.2, x.1)
    simp only [maslovForm_apply]
    ac_rfl
  exact (congrArg classOf he).trans (classOf_comp _ _ e.surjective)

/-- Swapping the last two entries reverses the sign of the ambient form. -/
theorem maslov_swap (hη : η.IsAlt) : maslov η L N M = maslov (-η) L M N := by
  let e := (LinearEquiv.refl k L).prodCongr (LinearEquiv.prodComm k N M)
  have he : maslovForm η L N M = (maslovForm (-η) L M N).comp e.toLinearMap := by
    ext x
    change maslovForm η L N M x = maslovForm (-η) L M N (x.1, x.2.2, x.2.1)
    simp only [maslovForm_apply, LinearMap.neg_apply, hη.neg_eq]
    ac_rfl
  exact (congrArg classOf he).trans (classOf_comp _ _ e.surjective)

omit [Invertible (2 : k)] [FiniteDimensional k V] in
theorem maslovForm_neg : maslovForm (-η) L M N = -maslovForm η L M N := by
  ext x
  simp only [maslovForm_apply, LinearMap.neg_apply, neg_apply, neg_add]

variable {T : Type u} [AddCommGroup T] [Module k T] [FiniteDimensional k T]

/-- Transport to the three images under a form-preserving linear map. -/
theorem maslov_map (θ : LinearMap.BilinForm k T) (f : V →ₗ[k] T)
    (hf : ∀ x y, θ (f x) (f y) = η x y) :
    maslov θ (L.map f) (M.map f) (N.map f) = maslov η L M N := by
  let g := (f.submoduleMap L).prodMap ((f.submoduleMap M).prodMap (f.submoduleMap N))
  have hg : Function.Surjective g := by
    rintro ⟨x, y, z⟩
    obtain ⟨x', rfl⟩ := f.submoduleMap_surjective L x
    obtain ⟨y', rfl⟩ := f.submoduleMap_surjective M y
    obtain ⟨z', rfl⟩ := f.submoduleMap_surjective N z
    exact ⟨(x', y', z'), rfl⟩
  let Q := maslovForm θ (L.map f) (M.map f) (N.map f)
  have he : Q.comp g = maslovForm η L M N := by
    ext x
    change θ (f x.1) (f x.2.1) + θ (f x.2.1) (f x.2.2) + θ (f x.2.2) (f x.1) = _
    simp only [hf, maslovForm_apply]
  exact (classOf_comp Q g hg).symm.trans (congrArg classOf he)

open Langlands.SymmetricBilinear (orthogonalSum orthogonalSum_apply)

/-- Orthogonal sums give sums of Maslov classes, even for singular cyclic forms. -/
theorem maslov_prod (θ : LinearMap.BilinForm k T) (P Q R : Submodule k T) :
    maslov (orthogonalSum η θ) (L.prod P) (M.prod Q) (N.prod R) =
      maslov η L M N + maslov θ P Q R := by
  let d := ((M.prodEquiv Q).prodCongr (N.prodEquiv R)).trans
    (LinearEquiv.prodProdProdComm k M Q N R)
  let e := ((L.prodEquiv P).prodCongr d).trans
    (LinearEquiv.prodProdProdComm k L P (M × N) (Q × R))
  let S := (maslovForm η L M N).prod (maslovForm θ P Q R)
  have he : maslovForm (orthogonalSum η θ) (L.prod P) (M.prod Q) (N.prod R) =
      S.comp e.toLinearMap := by
    ext x
    simp only [maslovForm_apply, orthogonalSum_apply, QuadraticMap.comp_apply, S,
      QuadraticMap.prod_apply]
    change _ = η x.1.val.1 x.2.1.val.1 + η x.2.1.val.1 x.2.2.val.1 +
      η x.2.2.val.1 x.1.val.1 + (θ x.1.val.2 x.2.1.val.2 + θ x.2.1.val.2 x.2.2.val.2 +
      θ x.2.2.val.2 x.1.val.2)
    ac_rfl
  exact (congrArg classOf he).trans
    ((classOf_comp S _ e.surjective).trans (classOf_prod _ _))

end Langlands.Witt
