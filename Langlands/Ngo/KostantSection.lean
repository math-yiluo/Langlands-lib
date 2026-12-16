import Langlands.Ngo.ChevalleyRestriction
import Langlands.Ngo.PrincipalAction

/-! # The Kostant slice and section of the characteristic map -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme

universe u

namespace Langlands.Ngo

section

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- The translate of the scalar extension of the centralizer of `principalPlus p`
by the lowering vector. The span is over the test algebra. -/
def InKostantSlice {A : Type u} [CommRing A] [Algebra k A]
    (ξ : Additive (lieKernel G A)) : Prop :=
  ξ - lieKernelMapLinear G (Algebra.ofId k A) (principalMinus p) ∈
    Submodule.span A (lieKernelMapLinear G (Algebra.ofId k A) '' (principalCentralizer p : Set _))

/-- The section defines the inverse to the restriction of `χ` to the Kostant
slice. On every affine test, the points of the slice are exactly the fixed
points of the retraction. -/
def IsKostantSection (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum)
    (ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G) : Prop :=
  ε ≫ χ = 𝟙 _ ∧
    ∀ (A : Type u) [CommRing A] [Algebra k A] (ξ : Additive (lieKernel G A)),
      InKostantSlice p ξ ↔ (Lie.vectorPoints G A ξ ≫ χ) ≫ ε = Lie.vectorPoints G A ξ

variable {p} {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε ε' : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    {A : Type u} [CommRing A] [Algebra k A]

/-- Every value of the section lies in the translated subspace. -/
theorem IsKostantSection.mem (h : IsKostantSection p χ ε)
    (a : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶ toralBase k p.rootDatum) :
    InKostantSlice p ((Lie.vectorPoints G A).symm (a ≫ ε)) := by
  rw [h.2 A, Equiv.apply_symm_apply, Category.assoc a ε χ, h.1, Category.comp_id]

/-- On points of the slice, the characteristic map is a bijection with
explicit inverse induced by the section. -/
def IsKostantSection.sliceEquiv (h : IsKostantSection p χ ε)
    (A : Type u) [CommRing A] [Algebra k A] :
    {ξ : Additive (lieKernel G A) // InKostantSlice p ξ} ≃
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶ toralBase k p.rootDatum) where
  toFun ξ := Lie.vectorPoints G A ξ.val ≫ χ
  invFun a := ⟨(Lie.vectorPoints G A).symm (a ≫ ε), h.mem a⟩
  left_inv ξ := Subtype.ext ((Lie.vectorPoints G A).symm_apply_eq.mpr ((h.2 A ξ.val).mp ξ.property))
  right_inv a := by
    dsimp only
    rw [Equiv.apply_symm_apply, Category.assoc, h.1, Category.comp_id]

theorem IsKostantSection.comp_eq (h : IsKostantSection p χ ε)
    (h' : IsKostantSection p χ ε')
    (a : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶ toralBase k p.rootDatum) :
    a ≫ ε = a ≫ ε' := by
  have he := (h'.2 A _).mp (h.mem a)
  rw [Equiv.apply_symm_apply, Category.assoc a ε χ, h.1, Category.comp_id] at he
  exact he.symm

/-- Two sections inverse to the same restriction agree at the universal point. -/
theorem IsKostantSection.unique (h : IsKostantSection p χ ε)
    (h' : IsKostantSection p χ ε') : ε = ε' := by
  have he := h.comp_eq (A := toralInvariants k p.rootDatum) h' (𝟙 (toralBase k p.rootDatum))
  exact (Category.id_comp ε).symm.trans (he.trans (Category.id_comp ε'))

end

/-- Ngô, Lemma 1.2.1 and (1.2.2), for the specified Chevalley map. -/
def KostantSectionStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
      ∃! ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε

end Langlands.Ngo
