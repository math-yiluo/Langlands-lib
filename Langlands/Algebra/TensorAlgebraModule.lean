import Langlands.Algebra.CanonicalReynolds
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Tensor products of modules over algebras -/

open Function
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra.TensorAlgebraModule

variable {k A B V W : Type*} [Field k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [AddCommGroup V] [AddCommGroup W]
  [Module k V] [Module k W]

/-- Take tensor products of the endomorphisms giving two algebra actions. -/
def tensorAction (α : A →ₐ[k] Module.End k V) (β : B →ₐ[k] Module.End k W) :
    A ⊗[k] B →ₐ[k] Module.End k (V ⊗[k] W) :=
  Algebra.TensorProduct.lift
    ((Module.End.rTensorAlgHom k V W).comp α)
    ((Module.End.lTensorAlgHom k W V).comp β)
    (fun a b ↦ by
      change ((α a).rTensor W).comp ((β b).lTensor V) =
        ((β b).lTensor V).comp ((α a).rTensor W)
      rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor])

@[simp]
theorem tensorAction_tmul (α : A →ₐ[k] Module.End k V) (β : B →ₐ[k] Module.End k W)
    (a : A) (b : B) (v : V) (w : W) :
    tensorAction α β (a ⊗ₜ[k] b) (v ⊗ₜ[k] w) = α a v ⊗ₜ[k] β b w := by
  rw [tensorAction, Algebra.TensorProduct.lift_tmul]
  rfl

variable (k A B V W)
variable [Module A V] [Module B W] [IsScalarTower k A V] [IsScalarTower k B W]

/-- The module structure of a tensor product over the tensor product of its coefficient algebras. -/
abbrev tensorModule : Module (A ⊗[k] B) (V ⊗[k] W) :=
  Module.compHom (V ⊗[k] W)
    (tensorAction (Algebra.lsmul k k V : A →ₐ[k] Module.End k V)
      (Algebra.lsmul k k W : B →ₐ[k] Module.End k W)).toRingHom

theorem isScalarTower_tensorModule :
    letI : Module (A ⊗[k] B) (V ⊗[k] W) := tensorModule k A B V W
    IsScalarTower k (A ⊗[k] B) (V ⊗[k] W) :=
  letI : Module (A ⊗[k] B) (V ⊗[k] W) := tensorModule k A B V W
  ⟨fun c a v ↦ by
    let act := tensorAction (Algebra.lsmul k k V : A →ₐ[k] Module.End k V)
      (Algebra.lsmul k k W : B →ₐ[k] Module.End k W)
    change act (c • a) v = c • act a v
    rw [map_smul, LinearMap.smul_apply]⟩

@[simp]
theorem tmul_smul_tmul (a : A) (b : B) (v : V) (w : W) :
    letI : Module (A ⊗[k] B) (V ⊗[k] W) := tensorModule k A B V W
    (a ⊗ₜ[k] b) • (v ⊗ₜ[k] w) = (a • v) ⊗ₜ[k] (b • w) :=
  tensorAction_tmul (Algebra.lsmul k k V) (Algebra.lsmul k k W) a b v w

theorem finite_tensorModule [Module.Finite A V] [Module.Finite B W] :
    letI : Module (A ⊗[k] B) (V ⊗[k] W) := tensorModule k A B V W
    Module.Finite (A ⊗[k] B) (V ⊗[k] W) := by
  let : Module (A ⊗[k] B) (V ⊗[k] W) := tensorModule k A B V W
  obtain ⟨n, x, hx⟩ := Module.Finite.exists_fin (R := A) (M := V)
  obtain ⟨m, y, hy⟩ := Module.Finite.exists_fin (R := B) (M := W)
  let f (i : Fin n × Fin m) := x i.1 ⊗ₜ[k] y i.2
  let C := Submodule.span (A ⊗[k] B) (Set.range f)
  have hleft (v : V) (j : Fin m) : v ⊗ₜ[k] y j ∈ C := by
    have hv : v ∈ Submodule.span A (Set.range x) := by rw [hx]; trivial
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      exact Submodule.subset_span (Set.mem_range_self (i, j))
    | zero => simp [C]
    | add a b _ _ ha hb => rw [TensorProduct.add_tmul]; exact C.add_mem ha hb
    | smul a v _ hv =>
      have h := C.smul_mem (a ⊗ₜ[k] (1 : B)) hv
      rwa [tmul_smul_tmul, one_smul] at h
  have hright (v : V) (w : W) : v ⊗ₜ[k] w ∈ C := by
    have hw : w ∈ Submodule.span B (Set.range y) := by rw [hy]; trivial
    induction hw using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨j, rfl⟩ := hu
      exact hleft v j
    | zero => simp [C]
    | add a b _ _ ha hb => rw [TensorProduct.tmul_add]; exact C.add_mem ha hb
    | smul b w _ hw =>
      have h := C.smul_mem ((1 : A) ⊗ₜ[k] b) hw
      rwa [tmul_smul_tmul, one_smul] at h
  have hC (t : V ⊗[k] W) : t ∈ C := by
    induction t using TensorProduct.inductionOn with
    | tmul v w => exact hright v w
    | add a b ha hb => exact C.add_mem ha hb
  exact Module.Finite.of_fg_top (Submodule.fg_def.mpr
    ⟨Set.range f, Set.finite_range f, top_unique fun t _ ↦ hC t⟩)

variable {k A B V W}

variable {G : Type*} [Group G]

theorem tprod_smul (ρ : Representation k G A) (σ : Representation k G B)
    (π : Representation k G V) (τ : Representation k G W)
    (hπ : ∀ (g : G) (a : A) (v : V), π g (a • v) = ρ g a • π g v)
    (hτ : ∀ (g : G) (b : B) (w : W), τ g (b • w) = σ g b • τ g w)
    (g : G) (a : A ⊗[k] B) (t : V ⊗[k] W) :
    letI : Module (A ⊗[k] B) (V ⊗[k] W) := tensorModule k A B V W
    π.tprod τ g (a • t) = ρ.tprod σ g a • π.tprod τ g t := by
  let : Module (A ⊗[k] B) (V ⊗[k] W) := tensorModule k A B V W
  induction a using TensorProduct.inductionOn generalizing t with
  | add a b ha hb => simp only [add_smul, map_add, ha, hb]
  | tmul a b =>
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => simp only [smul_add, map_add, hu, hv]
    | tmul v w =>
      simp only [tmul_smul_tmul, Representation.tprod_apply, TensorProduct.map_tmul, hπ, hτ]

omit [Module A V] [Module B W] [IsScalarTower k A V] [IsScalarTower k B W] in
theorem tprod_multiplicative (ρ : Representation k G A) (σ : Representation k G B)
    (hρ : CanonicalReynolds.IsMultiplicative ρ) (hσ : CanonicalReynolds.IsMultiplicative σ) :
    CanonicalReynolds.IsMultiplicative (ρ.tprod σ) := by
  constructor
  · intro g
    change TensorProduct.map (ρ g) (σ g) ((1 : A) ⊗ₜ[k] (1 : B)) = _
    rw [TensorProduct.map_tmul, hρ.map_one, hσ.map_one]
    rfl
  · intro g a b
    induction a using TensorProduct.inductionOn generalizing b with
    | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']
    | tmul a a' =>
      induction b using TensorProduct.inductionOn with
      | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']
      | tmul b b' =>
        simp only [Representation.tprod_apply, Algebra.TensorProduct.tmul_mul_tmul,
          TensorProduct.map_tmul, hρ.map_mul, hσ.map_mul]

end Langlands.Algebra.TensorAlgebraModule
