import Langlands.Ngo.Nonstandard.JetPolynomial
import Langlands.Ngo.Counting.ScalarFrobenius

/-! # Descent of linear jet coordinates from the geometric section space -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory AlgebraicGeometry TensorProduct Module
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Nonstandard.CameralJetCoordinates
open Hitchin Hitchin.JetFlat

variable {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]

section
variable {F : Type u} [Field F] [Algebra k F] {I J : Type u} [Fintype J]
  (b : Basis I k V)

/-- A matrix over an extension descends exactly when the images of the
basis vectors have all their coordinates in the ground field. -/
theorem descends_iff (f : F ⊗[k] V →ₗ[F] (J → F)) :
    (∃ g : V →ₗ[k] (J → k), ∀ v,
      ((Pi.basisFun k J).baseChange F).equivFun (g.baseChange F v) = f v) ↔
    ∀ i j, f (1 ⊗ₜ[k] b i) j ∈ Set.range (algebraMap k F) := by
  constructor
  · rintro ⟨g, h⟩ i j
    refine ⟨g (b i) j, ?_⟩
    rw [← h]
    simp [Basis.equivFun_apply, Algebra.smul_def]
  · intro h
    choose a ha using h
    let g := b.constr k a
    let c := ((Pi.basisFun k J).baseChange F).equivFun
    have eq : c.toLinearMap.comp (g.baseChange F) = f := by
      apply (b.baseChange F).ext
      intro i
      ext j
      simp [c, g, Basis.equivFun_apply, Algebra.smul_def, ha]
    exact ⟨g, fun v => DFunLike.congr_fun eq v⟩

/-- A Frobenius test on the columns suffices over a finite field. -/
theorem descends_iff_fixed [Fintype k] (f : F ⊗[k] V →ₗ[F] (J → F)) :
    (∃ g : V →ₗ[k] (J → k), ∀ v,
      ((Pi.basisFun k J).baseChange F).equivFun (g.baseChange F v) = f v) ↔
    ∀ i j, f (1 ⊗ₜ[k] b i) j ^ Fintype.card k = f (1 ⊗ₜ[k] b i) j := by
  rw [descends_iff b f]
  simp only [FiniteField.pow_card_eq_self_iff_mem_range (algebraMap k F)]

end

section
variable [Module.Finite k V] {X : Over (sp k)} {C : Over X.left}
  (e : (schemeYoneda (sp k)).obj (aff k (Module.Free.ChooseBasisIndex k V)) ≅ base X C)
  (F : Type u) [Field F] [Algebra k F]

/-- Use vector coordinates on the representing scheme to classify sections. -/
def representedSections : F ⊗[k] V ≃ Parameter X C (Over.mk (Spec.algebraMap k F)) :=
  (((Module.Free.chooseBasis k V).baseChange F).equivFun.toEquiv.trans
    (spaceEquiv _ (algebraMap k F)).symm).trans
      { toFun := fun a => (Over.pullback X.hom).map a ≫ evaluation X e
        invFun := fun a => classify X e a
        left_inv := classify_evaluation X e
        right_inv := evaluation_classify X e }

variable {n N : ℕ} {I : Type u} [Fintype I]
  (δ : Fin n → FormalDisc X (Spec.algebraMap k (AlgebraicClosure k)))
  (τ : ∀ i, DiscTrivialization C (δ i) I)

/-- Read the actual truncated arcs of the represented geometric sections. -/
def geometricJets (N : ℕ) (v : AlgebraicClosure k ⊗[k] V) :
    Fin n × (I × Fin N) → AlgebraicClosure k :=
  jetTuple (N := N) (RingHom.id (AlgebraicClosure k)) spec_id_comp δ τ
    (representedSections e (AlgebraicClosure k) v)

/-- Assemble an affine jet chart from a descended linear restriction. -/
def ofRepresentation (hd : Function.Injective (fun i => (δ i).point))
    (g : V →ₗ[k] (Fin n × (I × Fin N) → k))
    (hg : ∀ v, ((Pi.basisFun k (Fin n × (I × Fin N))).baseChange (AlgebraicClosure k)).equivFun
      (g.baseChange (AlgebraicClosure k) v) = geometricJets e δ τ N v) :
    CameralJetCoordinates X C n N where
  ι := I
  δ := δ
  distinct := hd
  τ := τ
  V := V
  ev := g
  sections := representedSections e (AlgebraicClosure k)
  compat := hg

variable (hd : Function.Injective (fun i => (δ i).point))
    (g : V →ₗ[k] (Fin n × (I × Fin N) → k))
    (hg : ∀ v, ((Pi.basisFun k (Fin n × (I × Fin N))).baseChange (AlgebraicClosure k)).equivFun
      (g.baseChange (AlgebraicClosure k) v) = geometricJets e δ τ N v)

attribute [local instance] add mod finV finite

theorem ofRepresentation_compatible (h : Function.Surjective (ofRepresentation e δ τ hd g hg).ev)
    (w₀ : (ofRepresentation e δ τ hd g hg).Index → k) :
    (ofRepresentation e δ τ hd g hg).Compatible h w₀ e := by
  intro v
  rfl

variable [Fintype k]

/-- Only the jets of the chosen basis sections have to be tested. -/
def FixedColumns (N : ℕ) : Prop :=
  ∀ i j, geometricJets e δ τ N (1 ⊗ₜ[k] Module.Free.chooseBasis k V i) j ^ Fintype.card k =
    geometricJets e δ τ N (1 ⊗ₜ[k] Module.Free.chooseBasis k V i) j

theorem geometricJets_descend_iff
    (hl : IsLinearMap (AlgebraicClosure k) (geometricJets e δ τ N)) :
    (∃ g : V →ₗ[k] (Fin n × (I × Fin N) → k), ∀ v,
      ((Pi.basisFun k (Fin n × (I × Fin N))).baseChange (AlgebraicClosure k)).equivFun
        (g.baseChange (AlgebraicClosure k) v) = geometricJets e δ τ N v) ↔
    FixedColumns e δ τ N :=
  descends_iff_fixed (Module.Free.chooseBasis k V) (IsLinearMap.mk' _ hl)

variable (hl : IsLinearMap (AlgebraicClosure k) (geometricJets e δ τ N))
  (hf : FixedColumns e δ τ N)

/-- Descend the geometric restriction to form the jet chart over the finite field. -/
def ofFixedColumns (hd : Function.Injective (fun i => (δ i).point))
    (hl : IsLinearMap (AlgebraicClosure k) (geometricJets e δ τ N))
    (hf : FixedColumns e δ τ N) : CameralJetCoordinates X C n N :=
  ofRepresentation e δ τ hd _ ((geometricJets_descend_iff e δ τ hl).mpr hf).choose_spec

theorem ofFixedColumns_compatible (h : Function.Surjective (ofFixedColumns e δ τ hd hl hf).ev)
    (w₀ : (ofFixedColumns e δ τ hd hl hf).Index → k) :
    (ofFixedColumns e δ τ hd hl hf).Compatible h w₀ e := by
  intro v
  rfl

end
end Langlands.Ngo.Nonstandard.CameralJetCoordinates
