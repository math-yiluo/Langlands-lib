import Langlands.BaseChange.Unitary.FrobeniusMatrixModel

/-!
# The ambient Frobenius group of an unramified unitary datum
-/

set_option autoImplicit false

open Matrix Topology ValuativeRel

namespace Langlands.BaseChange.Unitary

noncomputable section

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (D : UnramifiedUnitaryDatum n)

private theorem continuous_fixedConj (w : D.FixedIndex) :
    Continuous (D.fixedConj w w.property) := by
  have h {w v : D.W} (hv : v = w) (c : D.B v ≃+* D.B w) (hc : Continuous c) :
      Continuous ((RingEquiv.cast hv.symm).trans c) := by
    subst v
    exact hc
  exact h w.property (D.c w) (D.continuous_c w)

private abbrev fixedBase (w : D.FixedIndex) := fixedField (D.fixedConj w w.property)

private def fixedBaseData (w : D.FixedIndex) : LocalFieldData (D.fixedBase w) :=
  fixedFieldLocalData (D.fixedConj w w.property) (D.continuous_fixedConj w)
    (D.unramified w w.property).2

local instance (w : D.FixedIndex) : TopologicalSpace (D.fixedBase w) :=
  (D.fixedBaseData w).topology

local instance (w : D.FixedIndex) : ValuativeRel (D.fixedBase w) := (D.fixedBaseData w).valuativeRel

local instance (w : D.FixedIndex) : IsNonarchimedeanLocalField (D.fixedBase w) :=
  (D.fixedBaseData w).localField

private def fixedEmbedding (w : D.FixedIndex) :
    FrobeniusFieldEmbedding (D.fixedBase w) (D.B w) 2 (D.fixedConj w w.property) :=
  (nonempty_frobeniusFieldEmbedding_two _ (D.continuous_fixedConj w)
    (D.unramified w w.property).1 (D.unramified w w.property).2).some

variable [LinearOrder D.W]

private def pairedEmbedding (w : D.PairedIndex) :
    FrobeniusFieldEmbedding (D.B w) (D.B w) 1 (RingEquiv.refl (D.B w)) :=
  (nonempty_frobeniusFieldEmbedding_one (D.B w)).some

private def fixedModel (w : D.FixedIndex) : FrobeniusGroupModel (GL (Fin n) (D.B w)) :=
  (D.fixedEmbedding w).hermitianModel (D.J w) (D.form_fixed_hermitian w)

private def pairedModel (w : D.PairedIndex) :
    FrobeniusGroupModel (GL (Fin n) (D.B w) × GL (Fin n) (D.B w)) :=
  (D.pairedEmbedding w).exchangeModel (D.J w)

private def factorModel : FrobeniusGroupModel D.FactorGroup :=
  (FrobeniusGroupModel.pi D.fixedModel).prod (FrobeniusGroupModel.pi D.pairedModel)

/-- Kottwitz's completed Frobenius group for the unramified unitary datum. -/
def frobeniusModel : FrobeniusGroupModel D.H := D.factorModel.reindex D.factorCoordinates

theorem frobeniusModel_twist : D.frobeniusModel.twist = D.twist := by
  apply MulEquiv.ext
  intro g
  apply D.factorCoordinates.injective
  change D.factorCoordinates (D.factorCoordinates.symm (D.factorModel.twist (D.factorCoordinates g))) =
    D.factorCoordinates (D.twist g)
  rw [D.factorCoordinates.apply_symm_apply]
  exact Prod.ext (funext fun w => (D.factorCoordinates_twist_fixed g w).symm)
    (funext fun w => (D.factorCoordinates_twist_paired g w).symm)

theorem frobeniusModel_level : D.frobeniusModel.level = D.KH.subgroup := by
  ext g
  rw [D.mem_KH_iff_factorCoordinates]
  change ((∀ w : D.FixedIndex, w ∈ (Set.univ : Set D.FixedIndex) →
        (D.factorCoordinates g).1 w ∈ integralMatrices (D.B w) n) ∧
      (∀ w : D.PairedIndex, w ∈ (Set.univ : Set D.PairedIndex) →
        ((D.factorCoordinates g).2 w).1 ∈ integralMatrices (D.B w) n ∧
        ((D.factorCoordinates g).2 w).2 ∈ integralMatrices (D.B w) n)) ↔ _
  simp only [Set.mem_univ, true_implies]

theorem frobeniusModel_regular {g : D.H} (hg : D.IsRegularSemisimple g) :
    D.frobeniusModel.regular g := by
  change (∀ w : D.FixedIndex, ((D.factorCoordinates g).1 w).val.charpoly.Separable) ∧
    (∀ w : D.PairedIndex, ((D.factorCoordinates g).2 w).1.val.charpoly.Separable ∧
      ((D.factorCoordinates g).2 w).2.val.charpoly.Separable)
  refine ⟨fun w => hg w, fun w => ⟨hg w, ?_⟩⟩
  rw [D.factorCoordinates_paired]
  change ((g.val (D.bar w)).map (D.c w).toRingHom).charpoly.Separable
  rw [Matrix.charpoly_map]
  exact (hg _).map

end UnramifiedUnitaryDatum

end

end Langlands.BaseChange.Unitary
