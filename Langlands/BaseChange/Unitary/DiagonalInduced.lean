import Langlands.BaseChange.Unitary.DiagonalWeilIso
import Langlands.BaseChange.Unitary.WeilSimilitudeDiagram
import Langlands.GroupScheme.Torus.FiniteEtaleInduced

/-! # Inducedness of the diagonal torus of a restricted similitude group -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
universe u

namespace Langlands.BaseChange.Unitary.DiagonalParameter

open AdjointPattern PartnerProjection GroupScheme

private theorem formallyEtale_prod (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (hs : Algebra.FormallyEtale R S)
    (ht : Algebra.FormallyEtale R T) : Algebra.FormallyEtale R (S × T) := by
  let F : Bool → Type u := fun b => cond b S T
  let : ∀ b, CommRing (F b) := fun b => by cases b <;> unfold F <;> simp only [cond] <;> infer_instance
  let : ∀ b, Algebra R (F b) := fun b => by cases b <;> first | exact ‹Algebra R T› | exact ‹Algebra R S›
  let e : (∀ b, F b) ≃ₐ[R] S × T :=
    { toFun := fun x => (x true, x false)
      invFun := fun x b => match b with | true => x.1 | false => x.2
      left_inv := fun _ => funext fun b => by cases b <;> rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  rw [← Algebra.FormallyEtale.iff_of_equiv e, Algebra.FormallyEtale.pi_iff]
  intro b
  cases b
  · exact ht
  · exact hs

variable {W : Type u} [Fintype W] [DecidableEq W]
  {R : Type u} [CommRing R] {E : W → Type u} [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)]
  [∀ w, Algebra.Etale R (E w)]

omit [DecidableEq W] in
/-- The diagonal coefficient algebra is formally étale over the multiplier ring. -/
theorem coeff_formallyEtale (R : Type u) [CommRing R] (E : W → Type u) [∀ w, CommRing (E w)]
    [∀ w, Algebra R (E w)] [∀ w, Algebra.Etale R (E w)] (n : ℕ) :
    Algebra.FormallyEtale R (Coeff R E n) := by
  apply formallyEtale_prod
  · exact (Algebra.FormallyEtale.pi_iff _).2 fun _ =>
      (Algebra.FormallyEtale.pi_iff E).2 fun _ => inferInstance
  · exact (Algebra.FormallyEtale.pi_iff _).2 fun _ => inferInstance

variable {bar : W → W} {c : ∀ w, E (bar w) →ₐ[R] E w}
  (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)
  (hn : ScalarNorm c) {κ : W → Type u} [∀ w, Fintype (κ w)]
  (b : ∀ w, Module.Basis (κ w) R (E w))
  (ht : ScalarTrace c) (i : W) [Nontrivial (E i)]
  (A k : Type u) [CommRing A] [Field k] [Algebra A k] [Algebra A R]
  [Module.Finite A R] [Module.Free A R] [Algebra.Etale A R]
  [∀ w, Algebra A (E w)] [∀ w, IsScalarTower A R (E w)]

attribute [local instance] diagonal_affine diagonal_finiteType

include hn ht i in
set_option maxHeartbeats 1000000 in
/-- Every field fibre of the restricted diagonal similitude group is an induced torus. -/
theorem isInducedTorus (n : ℕ) :
    IsInducedTorus ((CommGroupScheme.baseChange (Spec.algebraMap A k)).obj
      (AffineWeil.commGroupScheme A R (diagonalGroup c hc b n).toGrp)) := by
  have : ∀ w, Module.Free R (E w) := fun w => Module.Free.of_basis (b w)
  have : ∀ w, Module.Finite R (E w) := fun w => Module.Finite.of_basis (b w)
  have : ∀ w, Module.Free A (E w) := fun w => Module.Free.trans (S := R)
  have : ∀ w, Module.Finite A (E w) := fun w => Module.Finite.trans R _
  have := coeff_formallyEtale R E n
  have : Algebra.FormallyEtale A (Coeff R E n) := Algebra.FormallyEtale.comp A R _
  exact AffineWeil.isInducedTorus_baseChange_of_weilGm k A R (Coeff R E n)
    (G := (diagonalGroup c hc b n).toGrp) (weilIso n hc hn b ht i)

end Langlands.BaseChange.Unitary.DiagonalParameter
