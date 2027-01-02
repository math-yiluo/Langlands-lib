import Langlands.Ngo.Nonstandard.JetCoordinatesDescent
import Langlands.Ngo.Nonstandard.MarkedDiscCoordinates

/-! # Jet coordinates from rational marks and rational charts -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory AlgebraicGeometry TensorProduct Module
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AlgebraicGeometry.SurjectiveReducedEpi

namespace Langlands.Ngo.Nonstandard.CameralJetCoordinates
open Hitchin Hitchin.JetFlat

variable {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
  {X : Over (sp k)} {C : Over X.left}
  (e : (schemeYoneda (sp k)).obj (aff k (Module.Free.ChooseBasisIndex k V)) ≅ base X C)

/-- The rational point corresponding to a ground-field vector. -/
def groundPoint (v : V) : Over.mk (𝟙 (sp k)) ⟶ aff k (Module.Free.ChooseBasisIndex k V) :=
  Over.homMk ((spaceEquiv _ (RingHom.id k)).symm ((Module.Free.chooseBasis k V).equivFun v)).left
    (by rw [Over.w]; change sm (RingHom.id k) = 𝟙 (sp k); rw [sm, CommRingCat.ofHom_id, Spec.map_id])

def groundSection (v : V) : Parameter X C (Over.mk (𝟙 (sp k))) :=
  (Over.pullback X.hom).map (groundPoint (k := k) v) ≫ evaluation X e

variable (F : Type u) [Field F] [Algebra k F]

abbrev toGround (k F : Type u) [Field k] [Field F] [Algebra k F] :
    Over.mk (Spec.algebraMap k F) ⟶ Over.mk (𝟙 (sp k)) :=
  Over.homMk (sm (algebraMap k F)) (Category.comp_id _)

theorem point_tmul (v : V) :
    (spaceEquiv _ (algebraMap k F)).symm
        (((Module.Free.chooseBasis k V).baseChange F).equivFun (1 ⊗ₜ[k] v)) =
      toGround k F ≫ groundPoint v := by
  apply (spaceEquiv _ (algebraMap k F)).injective
  rw [Equiv.apply_symm_apply]
  funext i
  let b := Module.Free.chooseBasis k V
  change _ = coord (sm (algebraMap k F) ≫ ((spaceEquiv _ (RingHom.id k)).symm
    (b.equivFun v)).left) i
  rw [coord_change]
  change _ = algebraMap k F (spaceEquiv _ (RingHom.id k)
    ((spaceEquiv _ (RingHom.id k)).symm (b.equivFun v)) i)
  rw [Equiv.apply_symm_apply]
  simp [b, Basis.equivFun_apply, Algebra.smul_def]

theorem representedSections_tmul (v : V) :
    representedSections e F (1 ⊗ₜ[k] v) =
      (Over.pullback X.hom).map (toGround k F) ≫ groundSection e v := by
  change (Over.pullback X.hom).map ((spaceEquiv _ (algebraMap k F)).symm
    (((Module.Free.chooseBasis k V).baseChange F).equivFun (1 ⊗ₜ[k] v))) ≫ evaluation X e = _
  rw [point_tmul, Functor.map_comp, Category.assoc]
  rfl

variable {n N : ℕ} {I : Type u}
  (δ : Fin n → FormalDisc X (𝟙 (sp k))) (τ : ∀ i, DiscTrivialization C (δ i) I)

abbrev geometricDisc (i : Fin n) : FormalDisc X (Spec.algebraMap k (AlgebraicClosure k)) :=
  MarkedDisc.extend (δ i) (algebraMap k (AlgebraicClosure k)) (Category.comp_id _)

abbrev geometricChart (i : Fin n) : DiscTrivialization C (geometricDisc δ i) I :=
  MarkedDisc.extendChart (δ i) (τ i) (algebraMap k (AlgebraicClosure k)) (Category.comp_id _)

theorem geometricDisc_injective (hd : Function.Injective (fun i => (δ i).point)) :
    Function.Injective fun i => (geometricDisc δ i).point := by
  have : Epi (sm (algebraMap k (AlgebraicClosure k))) := epi_SpecMap_of_fields _
  intro i j hij
  simp only [geometricDisc, MarkedDisc.point_extend] at hij
  exact hd ((cancel_epi (sm (algebraMap k (AlgebraicClosure k)))).mp hij)

/-- On a rational vector the geometric coefficients are the images of the
coefficients of the rational section, for every truncation order. -/
theorem geometricJets_tmul (N : ℕ) (v : V) :
    geometricJets e (geometricDisc δ) (geometricChart δ τ) N (1 ⊗ₜ[k] v) =
      algebraMap k (AlgebraicClosure k) ∘
        jetTuple (RingHom.id k) spec_id_comp δ τ (groundSection e v) := by
  let φ := algebraMap k (AlgebraicClosure k)
  have h : sm φ ≫ 𝟙 (sp k) = Spec.algebraMap k (AlgebraicClosure k) := Category.comp_id _
  unfold geometricJets geometricDisc geometricChart
  rw [MarkedDisc.tuple_extendChart φ h _ spec_id_comp φ h δ τ (RingHom.id_comp φ),
    representedSections_tmul]
  exact MarkedDisc.tuple_change δ τ φ h (groundSection e v)

variable [Fintype k]

theorem fixedColumns_rational (N : ℕ) : FixedColumns e (geometricDisc δ) (geometricChart δ τ) N := by
  intro i j
  rw [geometricJets_tmul, Function.comp_apply, ← map_pow, FiniteField.pow_card]

variable [Fintype I]
    (hd : Function.Injective (fun i => (δ i).point))
    (hl : IsLinearMap (AlgebraicClosure k)
      (geometricJets e (geometricDisc δ) (geometricChart δ τ) N))

/-- Rational disc coordinates require only geometric linearity to give a jet chart. -/
def ofRationalCharts (hd : Function.Injective (fun i => (δ i).point))
    (hl : IsLinearMap (AlgebraicClosure k)
      (geometricJets e (geometricDisc δ) (geometricChart δ τ) N)) :
    CameralJetCoordinates X C n N :=
  ofFixedColumns e _ _ (geometricDisc_injective δ hd) hl (fixedColumns_rational e δ τ N)

attribute [local instance] add mod finV finite

theorem ofRationalCharts_compatible
    (h : Function.Surjective (ofRationalCharts e δ τ hd hl).ev)
    (w₀ : (ofRationalCharts e δ τ hd hl).Index → k) :
    (ofRationalCharts e δ τ hd hl).Compatible h w₀ e := by
  intro v
  rfl

theorem ofRationalCharts_ev (v : V) :
    (ofRationalCharts e δ τ hd hl).ev v =
      jetTuple (N := N) (RingHom.id k) spec_id_comp δ τ (groundSection e v) := by
  let g : V →ₗ[k] (Fin n × (I × Fin N) → k) := (ofRationalCharts e δ τ hd hl).ev
  have hg : ((Pi.basisFun k (Fin n × (I × Fin N))).baseChange (AlgebraicClosure k)).equivFun
      (g.baseChange (AlgebraicClosure k) (1 ⊗ₜ[k] v)) =
        geometricJets e (geometricDisc δ) (geometricChart δ τ) N (1 ⊗ₜ[k] v) :=
    (ofRationalCharts e δ τ hd hl).compat _
  rw [geometricJets_tmul] at hg
  funext i
  apply (algebraMap k (AlgebraicClosure k)).injective
  change algebraMap k (AlgebraicClosure k) (g v i) = _
  simpa [Basis.equivFun_apply, Algebra.smul_def] using congrFun hg i

end Langlands.Ngo.Nonstandard.CameralJetCoordinates
