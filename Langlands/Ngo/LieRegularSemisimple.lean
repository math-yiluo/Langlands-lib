import Langlands.Ngo.ChevalleyRestriction
import Langlands.Ngo.LieRegular
import Langlands.Ngo.ToralCentralizer
import Langlands.Ngo.ToralDilation

/-! # Regular semisimple elements and conjugation on their centralizers -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo

section

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum)

/-- The regular semisimple locus is defined by the discriminant of the characteristic. -/
def lieRegularSemisimple : (Lie.vectorScheme G).left.Opens :=
  χ.left ⁻¹ᵁ toralRegular k p.rootDatum

variable {p χ}

theorem IsCharacteristicMap.regularSemisimple_invariant (hχ : IsCharacteristicMap p χ)
    {b : SchemeAction G (Lie.vectorScheme G)} (hb : Lie.RepresentsAdjoint G b) :
    b.IsInvariantOpen (lieRegularSemisimple p χ) := by
  change (b.hom ≫ χ).left ⁻¹ᵁ toralRegular k p.rootDatum =
    (snd G.X (Lie.vectorScheme G) ≫ χ).left ⁻¹ᵁ toralRegular k p.rootDatum
  rw [hχ.adjoint_hom b hb]

variable {A : Type u} [CommRing A] [Algebra k A]

/-- Invertibility of the full discriminant is an affine test for the whole
image to lie in the regular semisimple open. -/
theorem regularSemisimple_iff_unit (ξ : Additive (lieKernel G A))
    {c : toralInvariants k p.rootDatum →ₐ[k] A}
    (hc : Lie.vectorPoints G A ξ ≫ χ = toralBasePoints k p.rootDatum A c) :
    (Lie.vectorPoints G A ξ).left ⁻¹ᵁ lieRegularSemisimple p χ = ⊤ ↔
      IsUnit (c (rootDiscriminant k p.rootDatum)) := by
  change (Lie.vectorPoints G A ξ ≫ χ).left ⁻¹ᵁ toralRegular k p.rootDatum = ⊤ ↔ _
  rw [hc]
  change PrimeSpectrum.basicOpen (c (rootDiscriminant k p.rootDatum)) = ⊤ ↔ _
  simpa only [iSup_singleton, Ideal.span_singleton_eq_top] using
    (PrimeSpectrum.iSup_basicOpen_eq_top_iff' (s := {c (rootDiscriminant k p.rootDatum)}))

/-- This criterion on a toral element and all of its conjugates uses the
ordinary product of roots evaluated at the toral point. -/
theorem IsCharacteristicMap.regularSemisimple_toral_iff (hχ : IsCharacteristicMap p χ)
    {ξ : lieKernel p.torus.toGrp A}
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A} (hx : IsToralTangent ξ x)
    (a : Lie.AffinePoints G A) :
    (Lie.vectorPoints G A (adjoint G A a (toralVector p ξ))).left ⁻¹ᵁ
      lieRegularSemisimple p χ = ⊤ ↔ IsUnit (x (rootDiscriminant k p.rootDatum).val) := by
  apply regularSemisimple_iff_unit (p := p) (χ := χ)
    (c := x.comp (toralInvariants k p.rootDatum).val)
  rw [hχ.adjoint_eq, toralVector, hχ.toral_eq hx]
  exact ((algSpec (CommRingCat.of k)).map_comp (CommAlgCat.ofHom x).op
    (CommAlgCat.ofHom (toralInvariants k p.rootDatum).val).op).symm

/-- Commutativity of the whole stabilizer on a test algebra admitting a
regular toral conjugate. -/
theorem ToralCentralizerStatement.commute_conjugate (h : ToralCentralizerStatement.{u})
    (hc : GoodCharacteristic k p.base) {ξ : lieKernel p.torus.toGrp A}
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A} (hx : IsToralTangent ξ x)
    (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val)) (a g g' : Lie.AffinePoints G A)
    (hg : adjoint G A g (adjoint G A a (toralVector p ξ)) = adjoint G A a (toralVector p ξ))
    (hg' : adjoint G A g' (adjoint G A a (toralVector p ξ)) = adjoint G A a (toralVector p ξ)) :
    Commute g g' := by
  obtain ⟨t, ht, _⟩ := (h.conjugate_iff hc hx hu a g).mp hg
  obtain ⟨t', ht', _⟩ := (h.conjugate_iff hc hx hu a g').mp hg'
  apply (commute_iff_eq _ _).mpr
  apply (MulAut.conj a⁻¹).injective
  rw [map_mul, map_mul, MulAut.conj_apply, MulAut.conj_apply, inv_inv, ← ht, ← ht',
    ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm t t']

end

/-- The regular semisimple open lies in the regular open. Each geometric
fibre over the discriminant complement is a single orbit represented by
a point of the specified torus. -/
def LieRegularSemisimpleStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
      (∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
        lieRegularSemisimple p χ ≤ lieRegular p b) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
        (c : toralInvariants k p.rootDatum →ₐ[k] K), IsUnit (c (rootDiscriminant k p.rootDatum)) →
        ∃ (ξ : lieKernel p.torus.toGrp K)
          (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] K),
          IsToralTangent ξ x ∧ x.comp (toralInvariants k p.rootDatum).val = c ∧
          ∀ y : Additive (lieKernel G K), Lie.vectorPoints G K y ≫ χ =
            toralBasePoints k p.rootDatum K c →
            ∃ a : Lie.AffinePoints G K, adjoint G K a (toralVector p ξ) = y

namespace LieRegularSemisimpleStatement

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    {c : toralInvariants k p.rootDatum →ₐ[k] K}
    {x y : Additive (lieKernel G K)}

/-- Any two geometric points of a regular semisimple fibre are conjugate. -/
theorem conjugate (hrs : LieRegularSemisimpleStatement.{u})
    (hc : GoodCharacteristic k p.base) (hχ : IsCharacteristicMap p χ)
    (hu : IsUnit (c (rootDiscriminant k p.rootDatum)))
    (hx : Lie.vectorPoints G K x ≫ χ = toralBasePoints k p.rootDatum K c)
    (hy : Lie.vectorPoints G K y ≫ χ = toralBasePoints k p.rootDatum K c) :
    ∃ g : Lie.AffinePoints G K, adjoint G K g x = y := by
  obtain ⟨ξ, _, _, _, horbit⟩ := (hrs k G p hc χ hχ).2 K c hu
  obtain ⟨a, ha⟩ := horbit x hx
  obtain ⟨b, hb⟩ := horbit y hy
  refine ⟨b * a⁻¹, ?_⟩
  rw [← ha, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, hb]

/-- Elements stabilizing a geometric point of a regular semisimple fibre commute. -/
theorem commute (hrs : LieRegularSemisimpleStatement.{u})
    (ht : ToralCentralizerStatement.{u})
    (hc : GoodCharacteristic k p.base) (hχ : IsCharacteristicMap p χ)
    (hu : IsUnit (c (rootDiscriminant k p.rootDatum)))
    (hx : Lie.vectorPoints G K x ≫ χ = toralBasePoints k p.rootDatum K c)
    {g g' : Lie.AffinePoints G K} (hg : adjoint G K g x = x) (hg' : adjoint G K g' x = x) :
    Commute g g' := by
  obtain ⟨ξ, t, hξ, htc, horbit⟩ := (hrs k G p hc χ hχ).2 K c hu
  obtain ⟨a, ha⟩ := horbit x hx
  rw [← htc] at hu
  rw [← ha] at hg hg'
  exact ht.commute_conjugate hc hξ hu a g g' hg hg'

/-- Conjugation on the centralizer of `x` is independent of the element
transporting `x` to `y`, on geometric points. -/
theorem conj_eq (hrs : LieRegularSemisimpleStatement.{u})
    (ht : ToralCentralizerStatement.{u})
    (hc : GoodCharacteristic k p.base) (hχ : IsCharacteristicMap p χ)
    (hu : IsUnit (c (rootDiscriminant k p.rootDatum)))
    (hx : Lie.vectorPoints G K x ≫ χ = toralBasePoints k p.rootDatum K c)
    {a b g : Lie.AffinePoints G K} (ha : adjoint G K a x = y) (hb : adjoint G K b x = y)
    (hg : adjoint G K g x = x) :
    a * g * a⁻¹ = b * g * b⁻¹ := by
  have h : adjoint G K (b⁻¹ * a) x = x := by
    rw [map_mul, Module.End.mul_apply, ha, ← hb, ← Module.End.mul_apply,
      ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have he := (hrs.commute ht hc hχ hu hx h hg).eq
  calc
    _ = b * (b⁻¹ * a * g) * a⁻¹ := by group
    _ = b * (g * (b⁻¹ * a)) * a⁻¹ := by rw [he]
    _ = _ := by group

end LieRegularSemisimpleStatement

end Langlands.Ngo
