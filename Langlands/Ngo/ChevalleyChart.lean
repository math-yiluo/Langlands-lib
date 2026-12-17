import Langlands.Ngo.ChevalleyDominance
import Langlands.Ngo.ChevalleyDescent
import Langlands.GroupScheme.Rational.CharacterLatticeProof

/-! # Specialization of functions on the conjugation family -/

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace Langlands.Ngo.Chevalley

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

local notation "T" => p.torus.toGrp
local notation "S" => toralAlgebra k (characterLattice p.torus)
local notation "C" => Lie.functionAlgebra G

variable {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

theorem evaluation_map (f : A →ₐ[k] B) (v : Additive (lieKernel G A)) :
    Lie.evaluation G B (lieKernelMapLinear G f v) = f.comp (Lie.evaluation G A v) :=
  Lie.evaluation_naturality G f v

theorem conjugation_map (f : A →ₐ[k] B) (g : Lie.AffinePoints G A) (ξ : lieKernel T A) :
    f.comp (Lie.evaluation G A (adjoint G A g (toralVector p ξ))) =
      Lie.evaluation G B (adjoint G B (Lie.affineMap G f g)
        (toralVector p (lieKernelMap T f ξ))) := by
  rw [← evaluation_map, adjoint_naturality, vector_map]

/-- A function on the Lie algebra whose value on every conjugate of a toral vector
is given by a specified toral polynomial. -/
def Extends (F : C) (s : S) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra k A] (g : Lie.AffinePoints G A)
    (ξ : lieKernel T A) (x : S →ₐ[k] A), IsToralTangent ξ x →
      Lie.evaluation G A (adjoint G A g (toralVector p ξ)) F = x s

private theorem universal_pair :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra k D) (_ : IsDomain D)
      (g : Lie.AffinePoints G D) (ξ : lieKernel T D) (x : S →ₐ[k] D), IsToralTangent ξ x ∧
      ∀ (A : Type u) [CommRing A] [Algebra k A] (a : Lie.AffinePoints G A)
        (ζ : lieKernel T A) (y : S →ₐ[k] A), IsToralTangent ζ y →
          ∃ f : D →ₐ[k] A, Lie.affineMap G f g = a ∧ lieKernelMap T f ξ = ζ ∧ f.comp x = y := by
  let := p.isConnectedReductive.smooth
  let := p.isConnectedReductive.connectedSpace
  let H := Lie.coordinateAlgebra G
  have : IsDomain H := CharacterLatticeProof.isDomain_coord G
  let D := H ⊗[k] S
  have hD : IsDomain D := tensor_domain (k := k) H _
  let u : H →ₐ[k] D := Algebra.TensorProduct.includeLeft
  let x : S →ₐ[k] D := Algebra.TensorProduct.includeRight
  obtain ⟨e, he, hn⟩ := toralTangent k p.torus p.isSplitTorus
  let ξ := (e D).symm x
  have hξ : e D ξ = x := (e D).apply_symm_apply _
  let g := (Lie.pointCoordinates G).symm u
  have hg : Lie.pointCoordinates G g = u := Equiv.apply_symm_apply _ _
  refine ⟨D, inferInstance, inferInstance, hD, g, ξ, x, hξ ▸ he D ξ, ?_⟩
  intro A _ _ a ζ y hy
  let f := Algebra.TensorProduct.lift (Lie.pointCoordinates G a) y (fun _ _ => Commute.all _ _)
  have hfx : f.comp x = y := Algebra.TensorProduct.lift_comp_includeRight' _ _ _
  refine ⟨f, ?_, ?_, hfx⟩
  · apply (Lie.pointCoordinates G).injective
    rw [Lie.pointCoordinates_naturality, hg]
    exact Algebra.TensorProduct.lift_comp_includeLeft _ _ _
  · apply (e A).injective
    rw [hn, hξ, hfx, (he A ζ).unique hy]

/-- It suffices to lift toral functions at field points generic in the Lie algebra. -/
theorem extends_of_generic (hc : GoodCharacteristic k p.base) (s : S)
    (h : ∀ (L : Type u) [Field L] [Algebra k L] (g : Lie.AffinePoints G L)
      (ξ : lieKernel T L) (x : S →ₐ[k] L), IsToralTangent ξ x →
      Function.Injective (Lie.evaluation G L (adjoint G L g (toralVector p ξ))) →
        ∃ F : C, Lie.evaluation G L (adjoint G L g (toralVector p ξ)) F = x s) :
    ∃ F : C, Extends p F s := by
  obtain ⟨D, _, _, _, g, ξ, x, hx, hu⟩ := universal_pair p
  let e := Lie.evaluation G D (adjoint G D g (toralVector p ξ))
  have hinj : Function.Injective e := by
    obtain ⟨L, _, _, a, ζ, ha⟩ := dominance p hc
    obtain ⟨b, hb, _⟩ := toralTangent k p.torus p.isSplitTorus
    obtain ⟨f, hf, hf', _⟩ := hu L a ζ (b L ζ) (hb L ζ)
    have hfe : f.comp e = Lie.evaluation G L (adjoint G L a (toralVector p ζ)) := by
      unfold e
      rw [conjugation_map, hf, hf']
    have hf : Function.Injective (f.comp e) := hfe.symm ▸ ha
    exact fun _ _ h => hf (congrArg f h)
  let L := FractionRing D
  let i : D →ₐ[k] L := IsScalarTower.toAlgHom k D L
  have hi : Function.Injective i := IsFractionRing.injective D L
  have hinj' : Function.Injective (i.comp e) := hi.comp hinj
  unfold e at hinj'
  rw [conjugation_map] at hinj'
  obtain ⟨F, hF⟩ := h L _ _ _ (tangent_map p hx i) hinj'
  rw [← conjugation_map] at hF
  have hFD : e F = x s := hi hF
  refine ⟨F, ?_⟩
  intro A _ _ a ζ y hy
  obtain ⟨f, rfl, rfl, rfl⟩ := hu A a ζ y hy
  rw [← conjugation_map]
  exact congrArg f hFD

private theorem map_action (f : A →ₐ[k] B) (g : Lie.AffinePoints G A)
    (v : Additive (lieKernel G A)) :
    f.comp (Lie.evaluation G A (adjoint G A g v)) =
    Lie.evaluation G B (adjoint G B (Lie.affineMap G f g) (lieKernelMapLinear G f v)) := by
  rw [← evaluation_map, adjoint_naturality]

theorem adjoint_mul (a g : Lie.AffinePoints G A) (v : Additive (lieKernel G A)) :
    adjoint G A (a * g) v = adjoint G A a (adjoint G A g v) :=
  congrArg (fun f : Module.End A (Additive (lieKernel G A)) => f v) ((adjoint G A).map_mul' a g)

private theorem invariant_on_torus_conjugates {F : C} {s : S} (h : Extends p F s)
    (a g : Lie.AffinePoints G A) (ξ : lieKernel T A) :
    Lie.evaluation G A (adjoint G A a (adjoint G A g (toralVector p ξ))) F =
      Lie.evaluation G A (adjoint G A g (toralVector p ξ)) F := by
  obtain ⟨e, he, _⟩ := toralTangent k p.torus p.isSplitTorus
  have h₁ := h A (a * g) ξ _ (he A ξ)
  rw [adjoint_mul] at h₁
  exact h₁.trans (h A g ξ _ (he A ξ)).symm

private theorem simultaneous_base {P L : Type u} [CommRing P] [Algebra k P]
    [CommRing L] [Algebra k L] (y : P →ₐ[k] A) (e : P →ₐ[k] L) (he : Function.Injective e) :
    ∃ (D E : Type u) (_ : CommRing D) (_ : Algebra k D) (_ : CommRing E) (_ : Algebra k E)
      (u : A →ₐ[k] D) (v : P →ₐ[k] D) (r : D →ₐ[k] A) (t : D →ₐ[k] E) (j : L →ₐ[k] E),
      r.comp u = AlgHom.id k A ∧ r.comp v = y ∧ Function.Injective t ∧ t.comp v = j.comp e := by
  let r := Algebra.TensorProduct.lift (AlgHom.id k A) y (fun _ _ => Commute.all _ _)
  let t := Algebra.TensorProduct.map (AlgHom.id k A) e
  refine ⟨A ⊗[k] P, A ⊗[k] L, inferInstance, inferInstance, inferInstance, inferInstance,
    Algebra.TensorProduct.includeLeft, Algebra.TensorProduct.includeRight, r, t,
    Algebra.TensorProduct.includeRight, Algebra.TensorProduct.lift_comp_includeLeft _ _ _,
    Algebra.TensorProduct.lift_comp_includeRight' _ _ _, ?_,
    Algebra.TensorProduct.map_comp_includeRight _ _⟩
  exact Module.Flat.lTensor_preserves_injective_linearMap e.toLinearMap he

private theorem invariant_of_injection {F : C} {s : S} (h : Extends p F s)
    (a : Lie.AffinePoints G A) (v : Additive (lieKernel G A)) (t : A →ₐ[k] B)
    (ht : Function.Injective t) (g : Lie.AffinePoints G B) (ξ : lieKernel T B)
    (hv : t.comp (Lie.evaluation G A v) = Lie.evaluation G B (adjoint G B g (toralVector p ξ))) :
    Lie.evaluation G A (adjoint G A a v) F = Lie.evaluation G A v F := by
  have hv' := (Lie.evaluation G B).injective ((evaluation_map t v).trans hv)
  apply ht
  change (t.comp (Lie.evaluation G A (adjoint G A a v))) F =
    (t.comp (Lie.evaluation G A v)) F
  rw [map_action, ← evaluation_map, hv']
  exact invariant_on_torus_conjugates p h _ _ _

private theorem map_invariant {F : C} (l : A →ₐ[k] B) (g : Lie.AffinePoints G A)
    (v : Additive (lieKernel G A)) (h : Lie.evaluation G A (adjoint G A g v) F =
      Lie.evaluation G A v F) :
    Lie.evaluation G B (adjoint G B (Lie.affineMap G l g) (lieKernelMapLinear G l v)) F =
      Lie.evaluation G B (lieKernelMapLinear G l v) F := by
  rw [← map_action, evaluation_map]
  exact congrArg l h

private theorem specialize_invariant {F : C} (g : Lie.AffinePoints G A)
    (v : Additive (lieKernel G A)) (u : A →ₐ[k] B) (l : B →ₐ[k] A)
    (hl : l.comp u = AlgHom.id k A) (w : Additive (lieKernel G B))
    (hly : l.comp (Lie.evaluation G B w) = Lie.evaluation G A v)
    (H : Lie.evaluation G B (adjoint G B (Lie.affineMap G u g) w) F = Lie.evaluation G B w F) :
    Lie.evaluation G A (adjoint G A g v) F = Lie.evaluation G A v F := by
  have hg : Lie.affineMap G l (Lie.affineMap G u g) = g := by
    apply (Lie.pointCoordinates G).injective
    rw [Lie.pointCoordinates_naturality, Lie.pointCoordinates_naturality,
      ← AlgHom.comp_assoc, hl, AlgHom.id_comp]
  have hv := (Lie.evaluation G A).injective ((evaluation_map l w).trans hly)
  have H' := map_invariant l _ _ H
  rwa [hg, hv] at H'

set_option maxHeartbeats 1800000 in
/-- An extension from the family of conjugates is invariant on all test algebras. -/
theorem invariant {F : C} {s : S} (h : Extends p F s) (hc : GoodCharacteristic k p.base) :
    F ∈ adjointInvariants G := by
  intro A _ _ g v
  obtain ⟨L, _, _, a, ξ, hinj⟩ := dominance p hc
  obtain ⟨D, E, _, _, _, _, u, y, l, t, j, hl, hly, ht, htj⟩ :=
    simultaneous_base (k := k) (Lie.evaluation G A v)
      (Lie.evaluation G L (adjoint G L a (toralVector p ξ))) hinj
  let w := (Lie.evaluation G D).symm y
  have hw : Lie.evaluation G D w = y := Equiv.apply_symm_apply _ _
  refine specialize_invariant g v u l hl w (by rw [hw, hly]) ?_
  exact invariant_of_injection p h (Lie.affineMap G u g) w t ht (Lie.affineMap G j a)
    (lieKernelMap T j ξ) (by rw [hw, htj, conjugation_map])

end Langlands.Ngo.Chevalley
