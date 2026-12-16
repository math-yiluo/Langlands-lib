import Langlands.Ngo.GoodCharacteristic
import Langlands.Ngo.ToralTangent
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Lie.ElementCentralizerTangent
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Centralizers of regular toral elements -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo

section

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) {A : Type u} [CommRing A] [Algebra k A]

/-- The tangent vector in the ambient Lie algebra determined by a toral element. -/
def toralVector (ξ : lieKernel p.torus.toGrp A) : Additive (lieKernel G A) :=
  Additive.ofMul (Lie.targetMap p.inclusion A ξ)

/-- The torus fixes all its tangent vectors, including singular ones. -/
theorem toralVector_fixed (ξ : lieKernel p.torus.toGrp A) (t : Lie.AffinePoints p.torus.toGrp A) :
    adjoint G A (t ≫ p.inclusion.hom.hom) (toralVector p ξ) = toralVector p ξ := by
  apply Additive.toMul.injective
  change lieKernelConjugation G (t ≫ p.inclusion.hom.hom) (Lie.targetMap p.inclusion A ξ) = _
  rw [← Lie.targetMap_conjugation]
  apply congrArg (Lie.targetMap p.inclusion A)
  apply Subtype.ext
  rw [lieKernelConjugation_val, mul_comm (Lie.constant p.torus.toGrp t), mul_inv_cancel_right]

/-- The stabilizer on `A`-points is contained in the image of the torus. -/
def ToralStabilizerContained (ξ : lieKernel p.torus.toGrp A) : Prop :=
  ∀ g : Lie.AffinePoints G A, adjoint G A g (toralVector p ξ) = toralVector p ξ →
    ∃ t : Lie.AffinePoints p.torus.toGrp A, t ≫ p.inclusion.hom.hom = g

end

/-- Over the discriminant open the entire stabilizer lies in the torus,
on arbitrary affine tests. -/
def ToralCentralizerStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ (A : Type u) [CommRing A] [Algebra k A] (ξ : lieKernel p.torus.toGrp A)
      (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A),
      IsToralTangent ξ x → IsUnit (x (rootDiscriminant k p.rootDatum).val) →
        ToralStabilizerContained p ξ

section

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} {A : Type u} [CommRing A] [Algebra k A]
    {ξ : lieKernel p.torus.toGrp A} {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}

/-- A regular toral vector has precisely the given torus as stabilizer. -/
theorem ToralCentralizerStatement.fixed_iff (h : ToralCentralizerStatement.{u})
    (hc : GoodCharacteristic k p.base) (hx : IsToralTangent ξ x)
    (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val)) (g : Lie.AffinePoints G A) :
    adjoint G A g (toralVector p ξ) = toralVector p ξ ↔
      ∃! t : Lie.AffinePoints p.torus.toGrp A, t ≫ p.inclusion.hom.hom = g := by
  constructor
  · intro hg
    obtain ⟨t, ht⟩ := h k G p hc A ξ x hx hu g hg
    have : Mono p.inclusion.hom.hom := p.isMaximalTorus.2.1.mono_overHom
    exact ⟨t, ht, fun s hs => (cancel_mono p.inclusion.hom.hom).mp (hs.trans ht.symm)⟩
  · rintro ⟨t, rfl, _⟩
    exact toralVector_fixed p ξ t

/-- Conjugating a regular toral vector conjugates the whole stabilizer. -/
theorem ToralCentralizerStatement.conjugate_iff (h : ToralCentralizerStatement.{u})
    (hc : GoodCharacteristic k p.base) (hx : IsToralTangent ξ x)
    (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val)) (a g : Lie.AffinePoints G A) :
    adjoint G A g (adjoint G A a (toralVector p ξ)) = adjoint G A a (toralVector p ξ) ↔
      ∃! t : Lie.AffinePoints p.torus.toGrp A, t ≫ p.inclusion.hom.hom = a⁻¹ * g * a := by
  rw [← h.fixed_iff hc hx hu]
  constructor
  · intro hg
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hg,
      ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  · intro hg
    have he := congrArg (adjoint G A a) hg
    rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left,
      map_mul, Module.End.mul_apply] at he
    exact he

end

/-- For a vector over the ground field, identify the affine-test points of
the element centralizer with the image of the torus, using naturality of
toral coordinates. -/
theorem ToralCentralizerStatement.mem_elementCentralizer_iff
    (h : ToralCentralizerStatement.{u}) (ht : ToralTangentStatement.{u})
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} (hc : GoodCharacteristic k p.base)
    {ξ : lieKernel p.torus.toGrp k} {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] k}
    (hx : IsToralTangent ξ x) (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    {A : Type u} [CommRing A] [Algebra k A] (g : Lie.AffinePoints G A) :
    g ∈ (Lie.elementCentralizer G (toralVector p ξ).toMul).carrier
        ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))) ↔
      g ∈ (SubgroupFunctor.range p.inclusion).carrier
        ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))) := by
  obtain ⟨e, he, hn⟩ := ht k p.torus p.isSplitTorus
  let f := Algebra.ofId k A
  have hy := he A (lieKernelMap p.torus.toGrp f ξ)
  rw [hn k A f ξ, (he k ξ).unique hx] at hy
  have hm : lieKernelMapLinear G f (toralVector p ξ) =
      toralVector p (lieKernelMap p.torus.toGrp f ξ) :=
    congrArg Additive.ofMul (lieKernelMap_target p.inclusion f ξ)
  rw [Lie.mem_elementCentralizer_adjoint_iff, SubgroupFunctor.mem_range]
  change adjoint G A g (lieKernelMapLinear G f (toralVector p ξ)) =
    lieKernelMapLinear G f (toralVector p ξ) ↔ _
  rw [hm]
  constructor
  · intro hg
    exact h k G p hc A _ _ hy (hu.map f) g hg
  · rintro ⟨t, rfl⟩
    exact toralVector_fixed p _ t

end Langlands.Ngo
