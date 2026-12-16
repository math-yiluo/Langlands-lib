import Langlands.Ngo.GoodCharacteristic
import Langlands.Ngo.ToralTangent
import Langlands.GroupScheme.Lie.VectorScheme
import Langlands.GroupScheme.Lie.Adjoint
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.SchemeAction
import Langlands.GroupScheme.Torus.NilpotentConjugationAction

/-! # Chevalley restriction for the adjoint group action -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme

universe u

namespace Langlands.Ngo

section

variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]

/-- Invariance of functions under the adjoint action on all affine tests. -/
def adjointInvariants : Subalgebra R (Lie.functionAlgebra G) where
  carrier := { f | ∀ (A : Type u) [CommRing A] [Algebra R A]
      (g : Lie.AffinePoints G A) (ξ : Additive (lieKernel G A)),
      Lie.evaluation G A (adjoint G A g ξ) f = Lie.evaluation G A ξ f }
  mul_mem' ha hb A _ _ g ξ := by rw [map_mul, map_mul, ha A g ξ, hb A g ξ]
  add_mem' ha hb A _ _ g ξ := by rw [map_add, map_add, ha A g ξ, hb A g ξ]
  algebraMap_mem' r A _ _ g ξ := by rw [AlgHom.commutes, AlgHom.commutes]

end

section

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- Pullback along the actual inclusion of the toral Lie algebra, expressed
by its values over affine tests. -/
def IsToralRestriction
    (r : Lie.functionAlgebra G →ₐ[k] toralAlgebra k (characterLattice p.torus)) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra k A] (ξ : lieKernel p.torus.toGrp A)
    (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A),
    IsToralTangent ξ x → x.comp r =
      Lie.evaluation G A (Additive.ofMul (Lie.targetMap p.inclusion A ξ))

/-- The restriction isomorphism agrees with pullback on every invariant function. -/
def IsChevalleyRestriction (e : adjointInvariants G ≃ₐ[k] toralInvariants k p.rootDatum) : Prop :=
  ∃ r : Lie.functionAlgebra G →ₐ[k] toralAlgebra k (characterLattice p.torus),
    IsToralRestriction p r ∧ ∀ f : adjointInvariants G, (e f).val = r f.val

/-- The map from the Lie scheme to the toral quotient induced by the inverse
of the restriction isomorphism and the inclusion of adjoint invariants. -/
def characteristicMapOf (e : adjointInvariants G ≃ₐ[k] toralInvariants k p.rootDatum) :
    Lie.vectorScheme G ⟶ toralBase k p.rootDatum :=
  (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom ((adjointInvariants G).val.comp e.symm.toAlgHom)).op

/-- Intrinsic specification of the characteristic map for a pinning. -/
def IsCharacteristicMap (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum) : Prop :=
  ∃ e : adjointInvariants G ≃ₐ[k] toralInvariants k p.rootDatum,
    IsChevalleyRestriction p e ∧ χ = characteristicMapOf p e

variable {p} {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {A : Type u} [CommRing A] [Algebra k A]

private theorem vectorPoints_comp
    (e : adjointInvariants G ≃ₐ[k] toralInvariants k p.rootDatum)
    (ξ : Additive (lieKernel G A)) :
    Lie.vectorPoints G A ξ ≫ characteristicMapOf p e =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
        ((Lie.evaluation G A ξ).comp ((adjointInvariants G).val.comp e.symm.toAlgHom))).op := by
  change (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Lie.evaluation G A ξ)).op ≫
    (algSpec (CommRingCat.of k)).map _ = _
  rw [← Functor.map_comp]
  rfl

/-- The characteristic map is constant on the adjoint orbits on every affine test. -/
theorem IsCharacteristicMap.adjoint_eq (h : IsCharacteristicMap p χ)
    (g : Lie.AffinePoints G A) (ξ : Additive (lieKernel G A)) :
    Lie.vectorPoints G A (adjoint G A g ξ) ≫ χ = Lie.vectorPoints G A ξ ≫ χ := by
  obtain ⟨e, _, rfl⟩ := h
  rw [vectorPoints_comp, vectorPoints_comp]
  congr 3
  apply AlgHom.ext
  intro f
  exact (e.symm f).property A g ξ

/-- Invariance as an equality of scheme morphisms for any action representing
the adjoint action on dual-number points. -/
theorem IsCharacteristicMap.adjoint_hom (h : IsCharacteristicMap p χ)
    (b : SchemeAction G (Lie.vectorScheme G))
    (hb : ∀ (B : Type u) [CommRing B] [Algebra k B] (g : Lie.AffinePoints G B)
      (ξ : Additive (lieKernel G B)),
      b.act g (Lie.vectorPoints G B ξ) = Lie.vectorPoints G B (adjoint G B g ξ)) :
    b.hom ≫ χ = snd G.X (Lie.vectorScheme G) ≫ χ := by
  apply NilpotentConjugation.hom_ext_of_affine
  intro z
  refine ⟨⊤, trivial, ?_⟩
  intro B w _
  let g := w ≫ fst G.X (Lie.vectorScheme G)
  let x := w ≫ snd G.X (Lie.vectorScheme G)
  have hact : b.act g x ≫ χ = x ≫ χ := by
    obtain ⟨ξ, hξ⟩ := (Lie.vectorPoints G B).surjective x
    rw [← hξ, hb]
    exact h.adjoint_eq g ξ
  simpa only [SchemeAction.act, g, x, lift_comp_fst_snd, Category.assoc] using hact

/-- On toral tangent points the characteristic map is the Weyl quotient. -/
theorem IsCharacteristicMap.toral_eq (h : IsCharacteristicMap p χ)
    {ξ : lieKernel p.torus.toGrp A}
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A} (hx : IsToralTangent ξ x) :
    Lie.vectorPoints G A (Additive.ofMul (Lie.targetMap p.inclusion A ξ)) ≫ χ =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom x).op ≫ toralCover k p.rootDatum := by
  obtain ⟨e, ⟨r, hr, he⟩, rfl⟩ := h
  rw [vectorPoints_comp, ← hr A ξ x hx]
  have hcomp : (x.comp r).comp ((adjointInvariants G).val.comp e.symm.toAlgHom) =
      x.comp (toralInvariants k p.rootDatum).val := by
    apply AlgHom.ext
    intro f
    change x (r (e.symm f).val) = x f.val
    rw [← he, e.apply_symm_apply]
  rw [hcomp]
  exact (algSpec (CommRingCat.of k)).map_comp (CommAlgCat.ofHom x).op
    (CommAlgCat.ofHom (toralInvariants k p.rootDatum).val).op

end

/-- Ngô, Theorem 1.1.1, with uniqueness expressed using the inclusion. -/
def ChevalleyRestrictionStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∃! e : adjointInvariants G ≃ₐ[k] toralInvariants k p.rootDatum,
      IsChevalleyRestriction p e

end Langlands.Ngo
