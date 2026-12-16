import Langlands.Endoscopy.Parameter.ArthurWeights
import Langlands.Endoscopy.Parameter.ConstituentDuality

/-! # Arthur blocks with an irreducible first Weil representation -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind GlobalGL Langlands.VirtualRepresentation.Weil ExactCoefficients
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Langlands.FiniteRepresentation
open scoped Classical
universe u v

theorem weilConstituents_irreducible {G : Type u} [Group G] [TopologicalSpace G]
    (V : ContinuousObjects.{u,v} G) (hV : V.val.IsIrreducible) :
    weilConstituents V = {basisOf V hV} := by
  apply Multiset.ext.mpr
  intro b
  apply Nat.cast_injective (R := ℤ)
  rw [weilConstituents_count, coefficients_of_isIrreducible V hV]
  by_cases h : b = basisOf V hV <;> simp [Langlands.VirtualRepresentation.generator, h]

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)

/-- A tensor presentation in which restriction of the first factor along the Weil–Deligne
norm graph is irreducible. No self-duality is built into a block. -/
structure WeilArthurBlock (m n : ℕ+) where
  φ : LRep nonarchimedean (weilSubgroup F E) m
  A : ARep nonarchimedean (weilSubgroup F E) (m.val * n.val)
  tensor : TensorFormula m n φ A.val
  simple : (matrixObject (wdWeil (artinNorm F E) φ)).IsIrreducible

namespace WeilArthurBlock
variable {F E} {m m' n : ℕ+} (X : WeilArthurBlock F E m n) (s : QuadraticWeilLift F E)

/-- The actual first factor at the norm graph. -/
def weil : ContinuousObjects.{u,0} (weilSubgroup F E) :=
  ⟨_, wdWeil_matrixContinuous (artinNorm F E) X.φ⟩

/-- The irreducible class before the Arthur weights are applied. -/
def base : IrreducibleBasis.{u,0} (weilSubgroup F E) := basisOf X.weil X.simple

theorem singleton : matrixConstituents (wdWeil (artinNorm F E) X.φ) = {X.base} := by
  exact (show matrixConstituents (wdWeil (artinNorm F E) X.φ) = weilConstituents X.weil from
    dite_eq_left X.weil.property).trans (weilConstituents_irreducible X.weil X.simple)

theorem weights : infinitesimalClasses (aClassOf X.A) =
    ∑ j : Fin n, {twistBasisEquiv ((artinNorm F E).arthurWeight n j) X.base} := by
  change matrixConstituents (diagonalWeil X.A (artinNorm F E)) = _
  rw [diagonalWeil_tensor (artinNorm F E) X.φ X.A X.tensor, X.singleton]
  simp only [Multiset.map_singleton]

theorem weights_selfDual (h : s.conjugateDual X.base = X.base) :
    infinitesimalClasses (aClassOf X.A) = (s.weilWeightString X.base h n).classes :=
  infinitesimalClasses_tensor s X.base h X.φ X.A X.tensor X.singleton

theorem base_selfDual {B : LinearMap.BilinForm ℂ (Fin m → ℂ)}
    (h : IsInvariantPairing s.weilData (wdWeil (artinNorm F E) X.φ) B) :
    s.conjugateDual X.base = X.base := by
  have he := s.weilConstituents_stable X.weil (s.pairingEquiv _ h)
  rw [weilConstituents_irreducible X.weil X.simple, Multiset.map_singleton] at he
  exact Multiset.singleton_inj.mp he

theorem base_dual (Y : WeilArthurBlock F E m' n)
    (e : FiniteRepresentation.Equiv Y.weil.val (dual (restrict s.action.toMonoidHom X.weil.val))) :
    s.conjugateDual X.base = Y.base := by
  apply basis_ext
  apply forgetPropertyClass_injective _
  change underlyingClass _ (s.conjugateDual X.base) = underlyingClass _ Y.base
  rw [s.conjugateDual_class]
  exact Quotient.sound ⟨e.symm⟩

theorem weights_dual (Y : WeilArthurBlock F E m' n) (h : s.conjugateDual X.base = Y.base) :
    infinitesimalClasses (aClassOf Y.A) = (infinitesimalClasses (aClassOf X.A)).map s.conjugateDual := by
  rw [X.weights, Y.weights]
  change _ = Multiset.mapAddMonoidHom s.conjugateDual (∑ j : Fin n, _)
  rw [map_sum, ← Equiv.sum_comp (Fin.revPerm (n := n))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : (n.val : ℤ) - 1 - 2 * j.rev.val = -((n.val : ℤ) - 1 - 2 * j.val) := by
    rw [Fin.val_rev]; omega
  simp only [Multiset.mapAddMonoidHom_apply, Multiset.map_singleton, Fin.revPerm_apply,
    WeilNorm.arthurWeight, s.conjugateDual_halfTwist, h, he]

end WeilArthurBlock
end Langlands.Endoscopy.Parameter
