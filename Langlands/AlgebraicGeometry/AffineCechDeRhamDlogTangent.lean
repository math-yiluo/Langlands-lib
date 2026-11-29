import Langlands.AlgebraicGeometry.AffineCechDeRhamFirstChern
import Mathlib.Algebra.DualNumber

/-! # Evaluating a logarithmic differential on a dual-number point -/

noncomputable section

universe u

namespace Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] (r : A →ₐ[R] B)
  (g : A →ₐ[R] DualNumber B) (hg : ∀ a, (g a).fst = r a)

include hg in
private def epsilonDerivationAlong :
    letI := r.toRingHom.toAlgebra
    Derivation R A B := by
  letI := r.toRingHom.toAlgebra
  exact
    { toFun := fun a => (g a).snd
      map_add' := fun x y => by simp only [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun c x => by simp only [map_smul, TrivSqZeroExt.snd_smul, RingHom.id_apply]
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by
        change (g (x * y)).snd = r x * (g y).snd + r y * (g x).snd
        rw [map_mul]
        change (g x).fst * (g y).snd + (g x).snd * (g y).fst =
          r x * (g y).snd + r y * (g x).snd
        rw [hg, hg, mul_comm (g x).snd] }

include g hg in
/-- The epsilon coefficient of a dual-number point evaluates relative
differentials with scalar action through its augmentation. -/
def epsilonCotangent :
    letI := r.toRingHom.toAlgebra
    Ω[A⁄R] →ₗ[A] B := by
  let := r.toRingHom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun x => (r.commutes x).symm
  exact (epsilonDerivationAlong r g hg).liftKaehlerDifferential

@[simp]
lemma epsilonCotangent_D (a : A) :
    (epsilonCotangent r g hg) (KaehlerDifferential.D R A a) = (g a).snd := by
  let := r.toRingHom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun x => (r.commutes x).symm
  exact Derivation.liftKaehlerDifferential_comp_D (epsilonDerivationAlong r g hg) a

/-- If a transition unit has constant coefficient one, evaluation of
its logarithmic differential gives exactly its epsilon coefficient. -/
theorem epsilonCotangent_dlog_of_augmentation_one (u : Aˣ) (hu : r (u : A) = 1) :
    (epsilonCotangent r g hg) (dlog (R := R) u) = (g (u : A)).snd := by
  let := r.toRingHom.toAlgebra
  have hinv : r ((u⁻¹ : Aˣ) : A) = 1 := calc
    r ((u⁻¹ : Aˣ) : A) = r ((u⁻¹ : Aˣ) : A) * r (u : A) := by rw [hu, mul_one]
    _ = 1 := by rw [← map_mul]; simp
  rw [dlog, map_smul, epsilonCotangent_D]
  change r ((u⁻¹ : Aˣ) : A) * (g (u : A)).snd = (g (u : A)).snd
  rw [hinv, one_mul]

end Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms
