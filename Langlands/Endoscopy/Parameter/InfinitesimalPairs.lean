import Langlands.Endoscopy.Parameter.WeilConstituents
import Langlands.Endoscopy.Parameter.DualPairs
import Langlands.Endoscopy.Parameter.BetaInduction

/-! # The number of pairs in a family of infinitesimal parameters -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Langlands.VirtualRepresentation.Weil LocalKind DualPairs
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
universe u
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {n t : ℕ}
  {d : Fin t → ℕ}

/-- The multiset of the infinitesimal parameter depends only on the Arthur class. -/
def infinitesimalClasses : AClass nonarchimedean (weilSubgroup F E) n →
    Multiset (IrreducibleBasis.{u,0} (weilSubgroup F E)) :=
  Quotient.lift (fun A => matrixConstituents (diagonalWeil A (artinNorm F E))) (by
    rintro A B ⟨g,hg⟩
    exact diagonalWeil_constituents_congr _ A B g hg)

namespace QuadraticWeilLift
variable (s : QuadraticWeilLift F E)
  (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i))
  (Y : ∀ i, AClass nonarchimedean (weilSubgroup F E) (d i))

/-- The statistic on matrix homomorphisms used for the signed product. -/
def weilPairCount (ρ : ∀ i, weilSubgroup F E →* ComplexGL (d i)) : ℕ :=
  pairCount s.conjugateDual (∑ i, matrixConstituents (ρ i))

/-- Count pairs only after collecting the constituents of all summands. -/
def infinitesimalPairs : ℕ := pairCount s.conjugateDual (∑ i, infinitesimalClasses (Y i))

theorem infinitesimalPairs_apply : s.infinitesimalPairs (fun i => aClassOf (X i)) =
    s.weilPairCount (d := d) (fun i => diagonalWeil (X i) (artinNorm F E)) := rfl

theorem infinitesimalPairs_labeling {L S : Multiset (IrreducibleBasis.{u,0} (weilSubgroup F E))}
    (h : Labeling s.conjugateDual (∑ i, infinitesimalClasses (Y i)) L S) :
    s.infinitesimalPairs Y = L.card := h.pairCount_eq s.conjugateDual_involutive

theorem infinitesimalPairs_exists
    (h : (∑ i, infinitesimalClasses (Y i)).map s.conjugateDual = ∑ i, infinitesimalClasses (Y i)) :
    ∃ L S, Labeling s.conjugateDual (∑ i, infinitesimalClasses (Y i)) L S ∧
      L.card = s.infinitesimalPairs Y := by
  obtain ⟨L,S,hl⟩ := exists_labeling _ _ s.conjugateDual_involutive h
  exact ⟨L,S,hl,(s.infinitesimalPairs_labeling Y hl).symm⟩

theorem infinitesimalPairs_independent (r : QuadraticWeilLift F E) (e : Equiv.Perm (Fin t)) :
    r.infinitesimalPairs (d := d ∘ e) (fun i => Y (e i)) = s.infinitesimalPairs Y := by
  unfold infinitesimalPairs
  rw [r.conjugateDual_lift s, Equiv.sum_comp e (fun i => infinitesimalClasses (Y i))]

theorem infinitesimalPairs_swap :
    s.infinitesimalPairs (d := d) (fun i => swapClass (Y i)) = s.infinitesimalPairs Y := by
  have h (i : Fin t) : infinitesimalClasses (swapClass (Y i)) = infinitesimalClasses (Y i) :=
    Quotient.inductionOn (Y i) fun _ => rfl
  unfold infinitesimalPairs
  simp_rw [h]

theorem infinitesimalPairs_diagonalAt (k : Fin t) :
    s.infinitesimalPairs (fun i => aClassOf (diagonalAt X k i)) =
      s.infinitesimalPairs (fun i => aClassOf (X i)) := by
  rw [infinitesimalPairs_apply, infinitesimalPairs_apply]
  simp only [diagonalAt_diagonalWeil]

end QuadraticWeilLift
end Langlands.Endoscopy.Parameter
