import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # Moving a regular chart inside its Cartan subalgebra -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

universe u

variable {F : Type u} [Field F]

/-- Precomposing with an isomorphism does not change the range. -/
theorem range_comp_isIso {G H H' : GroupScheme (Spec (CommRingCat.of F))} (f : H' ⟶ H)
    [IsIso f] (j : H ⟶ G) : SubgroupFunctor.range (f ≫ j) = SubgroupFunctor.range j := by
  apply SubgroupFunctor.ext
  intro T
  ext x
  rw [SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y ≫ f.hom.hom, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨y ≫ (inv f).hom.hom, ?_⟩
    have h1 : (inv f).hom.hom ≫ f.hom.hom = 𝟙 _ := by
      change (inv f ≫ f).hom.hom = _
      rw [IsIso.inv_hom_id]
      rfl
    change (y ≫ (inv f).hom.hom) ≫ f.hom.hom ≫ j.hom.hom = y ≫ j.hom.hom
    rw [Category.assoc, ← Category.assoc (inv f).hom.hom, h1, Category.id_comp]

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- A regular point in the image of the Lie algebra of the torus of a chart has a chart
with the same torus: its centralizer contains the torus and is a maximal torus. -/
def RegularChart.move {x : Space G} (X : RegularChart x) {x' : Space G} (hx' : Regular G x')
    (t' : lieKernel X.T.toGrp F) (ht' : Lie.targetMap X.i F t' = x'.toMul) :
    RegularChart x' where
  T := X.T
  i := X.i
  maximal := X.maximal
  represents := by
    obtain ⟨-, S, j, hj, hrep⟩ := hx'
    have hX : ∃ Y, Lie.targetMap X.i F Y = x'.toMul := ⟨t', ht'⟩
    have hf := Lie.elementCentralizerTorusFactor_comp j hrep X.i hX
    have hiso : IsIso (Lie.elementCentralizerTorusFactor j hrep X.i hX) :=
      X.maximal.2.2 S j _ hj.1 hj.2.1 hf
    refine ⟨X.represents.1, ?_⟩
    rw [← hrep.2, ← hf, range_comp_isIso]
  regular := hx'
  t := t'
  point := ht'

@[simp] theorem RegularChart.move_T {x : Space G} (X : RegularChart x) {x' : Space G}
    (hx' : Regular G x') (t' : lieKernel X.T.toGrp F) (ht' : Lie.targetMap X.i F t' = x'.toMul) :
    (X.move hx' t' ht').T = X.T := rfl

end Langlands.Endoscopy.LieTrace
