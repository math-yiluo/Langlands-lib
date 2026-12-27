import Langlands.Endoscopy.GenericIntertwining.CenteredBlock
import Langlands.WeilDeligne.DirectSum

/-! # Reflected factors for finite sums of centered blocks -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization

open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne ConductorExponent
open Langlands.Endoscopy.LocalFactor WeilDeligneRepresentation
open scoped DirectSum
universe u v

namespace ConjugatePairEquiv
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Sums
variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

private def coordinateDual (e : ∀ i, V i ≃ₗ⋆[ℂ] Module.Dual ℂ (V i)) :
    (∀ i, V i) ≃ₗ⋆[ℂ] ∀ i, Module.Dual ℂ (V i) where
  toFun x i := e i (x i)
  invFun f i := (e i).symm (f i)
  left_inv x := funext fun i => (e i).symm_apply_apply (x i)
  right_inv f := funext fun i => (e i).apply_symm_apply (f i)
  map_add' x y := funext fun i => map_add (e i) (x i) (y i)
  map_smul' c x := funext fun i => map_smulₛₗ (e i) c (x i)

private def sumDual (e : ∀ i, V i ≃ₗ⋆[ℂ] Module.Dual ℂ (V i)) :
    (⨁ i, V i) ≃ₗ⋆[ℂ] Module.Dual ℂ (⨁ i, V i) :=
  ((DirectSum.linearEquivFunOnFintype ℂ ι V).trans (coordinateDual e)).trans (DFinsupp.lsum ℂ)

private theorem sumDual_lof (e : ∀ i, V i ≃ₗ⋆[ℂ] Module.Dual ℂ (V i))
    (x : ⨁ i, V i) (i : ι) (y : V i) :
    sumDual e x (DirectSum.lof ℂ ι V i y) = e i (x i) y :=
  DFinsupp.lsum_single ℂ (fun j => e j (x j)) i y

private theorem sumDual_ext (e : ∀ i, V i ≃ₗ⋆[ℂ] Module.Dual ℂ (V i))
    (a : ∀ i, Module.End ℂ (V i)) (x : ⨁ i, V i) (l : Module.Dual ℂ (⨁ i, V i))
    (h : ∀ i y, e i (a i (x i)) y = l (DirectSum.lof ℂ ι V i y)) :
    sumDual e (DirectSum.lmap a x) = l := by
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sumDual_lof, DirectSum.lmap_apply]
  exact h i y

end Sums

variable {G : Type*} [Group G] {ν : G →* ℂˣ}

/-- The conjugate dual of a finite direct sum, tested on the canonical inclusions. -/
def sum (A : ι → WeilDeligneRepresentation ℂ G ν)
    (e : ∀ i, ConjugatePairEquiv (A i) (A i).dual) :
    ConjugatePairEquiv (directSum A) (directSum A).dual := by
  let V := fun i => (A i : Type _)
  let f : ∀ i, V i ≃ₗ⋆[ℂ] Module.Dual ℂ (V i) := fun i => (e i).equiv
  refine ⟨sumDual f, ?_, ?_⟩
  · intro g x
    change (⨁ i, V i) at x
    refine sumDual_ext f (fun i => (A i).representation g) x _ ?_
    intro i y
    change f i ((A i).representation g (x i)) y =
      sumDual f x (DirectSum.lmap (fun j => (A j).representation g⁻¹) (DirectSum.lof ℂ ι V i y))
    rw [DirectSum.lmap_lof, sumDual_lof]
    exact LinearMap.congr_fun ((e i).action g (x i)) y
  · intro x
    change (⨁ i, V i) at x
    refine sumDual_ext f (fun i => (A i).monodromy) x _ ?_
    intro i y
    change f i ((A i).monodromy (x i)) y =
      -sumDual f x (DirectSum.lmap (fun j => (A j).monodromy) (DirectSum.lof ℂ ι V i y))
    rw [DirectSum.lmap_lof, sumDual_lof]
    exact LinearMap.congr_fun ((e i).monodromy (x i)) y

/-- Pull the conjugate-linear duality on the model back to the original pair. -/
def pullback {A B : WeilDeligneRepresentation ℂ G ν} (e : ConjugatePairEquiv B B.dual)
    (i : WeilDeligneRepresentation.Equiv A B) : ConjugatePairEquiv A A.dual :=
  (e.symm.trans i.symm).symm.trans (WeilDeligneRepresentation.dualEquiv i)

end ConjugatePairEquiv

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- An explicit presentation by centered blocks, with unitarizable Weil factors. -/
structure CenteredDecomposition (A : Pair.{u,v} F E) where
  n : ℕ
  weil : Fin n → FiniteRepresentation.{0,u,max u v} ℂ (weilSubgroup F E)
  unitary : ∀ i, (weil i).IsUnitary
  length : Fin n → ℕ
  model : WeilDeligneRepresentation.Equiv A
    (directSum fun i => centeredBlock.{u,v} (weil i) (length i))

def CenteredDecomposition.conjugateDual {A : Pair.{u,v} F E} (d : CenteredDecomposition A) :
    ConjugatePairEquiv A A.dual :=
  (ConjugatePairEquiv.sum (fun i => centeredBlock.{u,v} (d.weil i) (d.length i))
    (fun i => centeredBlock.conjugateDual (d.weil i) (d.unitary i) (d.length i))).pullback d.model

theorem ReflectedPair.of_centered {A B : Pair.{u,v} F (base F)}
    {C : Conventions.{u,v} F (base F)}
    (hA : A.toFiniteRepresentation.IsContinuous) (hB : B.toFiniteRepresentation.IsContinuous)
    (i : WeilDeligneRepresentation.Equiv A.dual B) (d : CenteredDecomposition A) :
    ReflectedPair C A B hA hB :=
  ReflectedPair.of_conjugateDual hA hB i d.conjugateDual

end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
