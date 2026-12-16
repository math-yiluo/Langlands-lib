import Langlands.Endoscopy.Parameter.WeilArthurBlock
import Langlands.Endoscopy.Parameter.TemperedSpecialization

/-! # Recovering first factors from Arthur classes -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind GlobalGL Langlands.VirtualRepresentation.Weil
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] {d : ℕ}

/-- Keep the Weil and Deligne actions and set the Arthur argument to one. -/
def withoutArthur (A : ARep nonarchimedean G d) : ARep nonarchimedean G d :=
  ⟨inflateHom (restrictHom A.val),
    ⟨A.property.1.1, A.property.1.2.1, A.property.1.2.2.restrictHom.inflateHom⟩, A.property.2⟩

def withoutArthurClass : AClass nonarchimedean G d → AClass nonarchimedean G d :=
  Quotient.map withoutArthur (by
    rintro A B ⟨g,hg⟩
    exact ⟨g, fun t => hg (t.1,1)⟩)

variable [IsTopologicalGroup G] (ν : WeilNorm G) {m n : ℕ+}

theorem withoutArthur_tensor (φ : LRep nonarchimedean G m)
    (A : ARep nonarchimedean G (m.val * n.val)) (h : TensorFormula m n φ A.val) :
    matrixConstituents (diagonalWeil (withoutArthur A) ν) =
      ∑ _ : Fin n, matrixConstituents (wdWeil ν φ) := by
  have ht := matrixConstituents_tensor (diagonalWeil (withoutArthur A) ν) (wdWeil ν φ)
    (fun _ : Fin n => 1) (diagonalWeil_continuous ν _) (wdWeil_matrixContinuous ν φ)
  refine (ht ?_).trans ?_
  · intro w i j r s
    have he := arthurEntry_diagonal ν n 1 r s
    rw [map_one, map_one] at he
    exact (h (w,ν.diagonal w) 1 i j r s).trans
      (congrArg (fun z => (wdWeil ν φ w).val i j * z) he)
  · simp only [twistBasisEquiv_one, Equiv.coe_refl, Multiset.map_id]

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- Support after restriction to the norm graph in the first factor alone. -/
def baseSupport (A : AClass nonarchimedean (weilSubgroup F E) d) :
    Multiset (IrreducibleBasis.{u,0} (weilSubgroup F E)) :=
  (infinitesimalClasses (withoutArthurClass A)).dedup

theorem WeilArthurBlock.baseSupport_eq (X : WeilArthurBlock F E m n) :
    baseSupport (aClassOf X.A) = {X.base} := by
  change (matrixConstituents (diagonalWeil (withoutArthur X.A) (artinNorm F E))).dedup = _
  rw [withoutArthur_tensor _ X.φ _ X.tensor, X.singleton]
  apply (Multiset.dedup_ext.mpr _).trans Multiset.dedup_singleton
  intro a
  rw [Multiset.mem_sum]
  exact ⟨fun ⟨_,_,h⟩ => h, fun h => ⟨⟨0,n.property⟩,Finset.mem_univ _,h⟩⟩

end Langlands.Endoscopy.Parameter
