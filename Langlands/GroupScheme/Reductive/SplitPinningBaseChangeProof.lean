import Langlands.GroupScheme.Reductive.SplitPinningBaseChange
import Langlands.GroupScheme.Reductive.PinningFieldBaseChange

/-! # Every split pinning has a base change along every field extension

The Library's scalar extension `SplitPinning.baseChangeField` of a split pinning along an
arbitrary field extension `K / k` has as torus the base change `T_K` of the pinned torus, as
inclusion the base change of the inclusion, as root datum the transport of the root datum of
`p` along the canonical lattice equivalences, the same root indices and simple roots, and as
simple-root vectors the images `1 ⊗ X_a`. With the identity of `T_K` and the identity of the
root indices it is therefore a base change of `p` in the sense of `SplitPinning.BaseChange`,
which proves `SplitPinning.BaseChangeExistsStatement`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Langlands.GroupScheme

namespace SplitPinning

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- The base change of the split pinning `p` along `K / k` given by the scalar extension
`baseChangeField`: its torus is `T_K` itself and its root indices are those of `p`. -/
def fieldBaseChange : p.BaseChange K where
  pinning := p.baseChangeField (K := K)
  torusIso := Iso.refl _
  inclusion_eq := Category.id_comp _
  indexEquiv := Equiv.refl _
  simple_iff i := by
    change i ∈ (p.baseChangeBase (F := K)).support ↔ i ∈ p.base.support
    rw [baseChangeBase_support]
  root_eq i := by
    rw [characterLattice.congr_apply, Iso.refl_inv]
    exact Category.id_comp _
  coroot_eq i := by
    rw [cocharacterLattice.congr_apply, Iso.refl_hom]
    exact Category.comp_id _
  rootVector_eq a := by
    have := p.isConnectedReductive.smooth
    obtain ⟨b, rfl⟩ := (p.baseChangeSimpleEquiv (F := K)).surjective a
    exact (p.baseChangeField_rootVector (K := K) b).trans rfl

@[simp]
theorem fieldBaseChange_pinning :
    (p.fieldBaseChange K).pinning = p.baseChangeField (K := K) :=
  rfl

@[simp]
theorem fieldBaseChange_torusIso :
    (p.fieldBaseChange K).torusIso = Iso.refl (p.baseChangeTorus K) :=
  rfl

@[simp]
theorem fieldBaseChange_indexEquiv :
    (p.fieldBaseChange K).indexEquiv = Equiv.refl p.rootIndex :=
  rfl

/-- **Existence of base changes of split pinnings.** Every split pinning of a connected
reductive group over a field `k` has a base change along every field extension `K / k`. -/
theorem baseChangeExists : SplitPinning.BaseChangeExistsStatement.{u} :=
  fun _ K _ _ _ _ _ p => ⟨p.fieldBaseChange K⟩

end SplitPinning

end Langlands.GroupScheme
