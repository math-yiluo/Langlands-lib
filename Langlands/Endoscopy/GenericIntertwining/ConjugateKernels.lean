import Langlands.Endoscopy.GenericIntertwining.DualConductors

/-! # Conjugate-linear transport on inertia-fixed monodromy kernels -/

noncomputable section
open scoped ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization

open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne ConductorExponent
open Langlands.Endoscopy.LocalFactor CoTempered.ReflectionAdjoint
universe u v

section Matrices
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private def conjugateCoords {n : ℕ} (b : Module.Basis (Fin n) ℂ V) (e : V ≃ₗ⋆[ℂ] W) :
    W ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun y i := conj (b.equivFun (e.symm y) i)
  invFun x := e (b.equivFun.symm (fun i => conj (x i)))
  left_inv y := by simp
  right_inv x := by
    funext i
    simp only [e.symm_apply_apply, b.equivFun.apply_symm_apply]
    exact star_star (x i)
  map_add' x y := by ext i; simp
  map_smul' c x := by
    funext i
    rw [map_smulₛₗ, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    exact congrArg (· * _) (star_star c)

theorem conjugateMatrices_of_equiv [FiniteDimensional ℂ V] (e : V ≃ₗ⋆[ℂ] W)
    {f : Module.End ℂ V} {g : Module.End ℂ W} (h : ∀ x, e (f x) = g (e x)) :
    ConjugateMatrices f g := by
  let b := Module.finBasis ℂ V
  let c := Module.Basis.ofEquivFun (conjugateCoords b e)
  have hc (i : Fin (Module.finrank ℂ V)) : c i = e (b i) := by
    apply (conjugateCoords b e).injective
    funext j
    change c.repr (c i) j = conj (b.equivFun (e.symm (e (b i))) j)
    rw [Module.Basis.repr_self_apply, e.symm_apply_apply, Module.Basis.equivFun_self]
    split <;> simp
  refine ⟨_, b, c, ?_⟩
  ext i j
  rw [LinearMap.toMatrix_apply, hc, ← h, Matrix.map_apply, LinearMap.toMatrix_apply]
  change conj (b.equivFun (e.symm (e (f (b j)))) i) = _
  rw [e.symm_apply_apply]
  rfl

end Matrices

variable {G : Type*} [Group G] {ν : G →* ℂˣ}

/-- A conjugate-linear isomorphism commuting with the Weil action and monodromy. -/
structure ConjugatePairEquiv (A B : WeilDeligneRepresentation ℂ G ν) where
  equiv : A ≃ₗ⋆[ℂ] B
  action : ∀ g x, equiv (A.representation g x) = B.representation g (equiv x)
  monodromy : ∀ x, equiv (A.monodromy x) = B.monodromy (equiv x)

namespace ConjugatePairEquiv
variable {A B C : WeilDeligneRepresentation ℂ G ν}

def symm (e : ConjugatePairEquiv A B) : ConjugatePairEquiv B A where
  equiv := e.equiv.symm
  action g y := by apply e.equiv.injective; rw [e.action]; simp
  monodromy y := by apply e.equiv.injective; rw [e.monodromy]; simp

def trans (e : ConjugatePairEquiv A B) (i : WeilDeligneRepresentation.Equiv B C) :
    ConjugatePairEquiv A C where
  equiv := e.equiv.trans i.representationEquiv.toLinearEquiv
  action g x := by
    rw [LinearEquiv.trans_apply, e.action]
    exact LinearMap.congr_fun (i.representationEquiv.isIntertwining' g) (e.equiv x)
  monodromy x := by
    rw [LinearEquiv.trans_apply, e.monodromy]
    exact LinearMap.congr_fun i.comm_monodromy (e.equiv x)

variable (I : Subgroup G) [I.Normal]

def onKernel (e : ConjugatePairEquiv A B) (x : A.inertiaKernelRepresentation I) :
    B.inertiaKernelRepresentation I :=
  ⟨⟨e.equiv x.val.val, by
    change B.monodromy (e.equiv x.val.val) = 0
    rw [← e.monodromy, show A.monodromy x.val.val = 0 from x.val.property, map_zero]⟩, by
    intro g
    apply Subtype.ext
    change B.representation g.val (e.equiv x.val.val) = e.equiv x.val.val
    rw [← e.action]
    exact congrArg e.equiv (congrArg Subtype.val (x.property g))⟩

def kernelEquiv (e : ConjugatePairEquiv A B) :
    A.inertiaKernelRepresentation I ≃ₗ⋆[ℂ] B.inertiaKernelRepresentation I where
  toFun := e.onKernel I
  invFun := e.symm.onKernel I
  left_inv x := Subtype.ext (Subtype.ext (e.equiv.symm_apply_apply x.val.val))
  right_inv x := Subtype.ext (Subtype.ext (e.equiv.apply_symm_apply x.val.val))
  map_add' x y := Subtype.ext (Subtype.ext (map_add e.equiv x.val.val y.val.val))
  map_smul' c x := Subtype.ext (Subtype.ext (map_smulₛₗ e.equiv c x.val.val))

theorem matrices (e : ConjugatePairEquiv A B) (g : G) :
    ConjugateMatrices (WeilDeligne.kernelOperator A I g) (WeilDeligne.kernelOperator B I g) :=
  conjugateMatrices_of_equiv (e.kernelEquiv I) fun x =>
    Subtype.ext (Subtype.ext (e.action g x.val.val))

end ConjugatePairEquiv

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {A B : Pair.{u,v} F (base F)} {C : Conventions.{u,v} F (base F)}

theorem ReflectedPair.of_conjugateDual (hA : A.toFiniteRepresentation.IsContinuous)
    (hB : B.toFiniteRepresentation.IsContinuous) (i : WeilDeligneRepresentation.Equiv A.dual B)
    (e : ConjugatePairEquiv A A.dual) : ReflectedPair C A B hA hB :=
  ReflectedPair.of_dual hA hB i
    ((e.trans i).matrices (CommonClosureWeilDeligne.inertia F (base F)) C.Φ.val)

end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
