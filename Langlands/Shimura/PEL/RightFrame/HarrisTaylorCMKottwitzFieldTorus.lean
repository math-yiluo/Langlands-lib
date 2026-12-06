import Langlands.Global.Arithmetic.ChebotarevPrimeRealizationProof

/-! # Diagonal fixed points in the dual coordinates of a field torus -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzGlobal

open NumberField IsDedekindDomain Langlands.Global

universe u v w

variable {F : Type u} [Field F] {L : Type v} [Field L] [Algebra F L]
  {P : Type w} [Field P] [Algebra F P]

/-- In the dual coordinates indexed by embeddings of a field, the scalar torus
maps to the constant coordinate functions. -/
def fieldTorusDiagonal : ℂˣ →* ((P →ₐ[F] L) → ℂˣ) where
  toFun a _ := a
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem exists_galois_comp_eq [Normal F L] (e j : P →ₐ[F] L) :
    ∃ g : L ≃ₐ[F] L, g.toAlgHom.comp e = j := by
  let : Algebra P L := e.toRingHom.toAlgebra
  let : IsScalarTower F P L := IsScalarTower.of_algebraMap_eq fun a => (e.commutes a).symm
  let f := j.liftNormal L
  refine ⟨AlgEquiv.ofBijective f (f.normal_bijective F L L), ?_⟩
  ext a
  exact j.liftNormal_commutes L a

/-- Fixed coordinates for every automorphism of a normal splitting field are diagonal. -/
theorem fieldTorus_eq_diagonal_of_fixed [Normal F L] (e : P →ₐ[F] L)
    (t : (P →ₐ[F] L) → ℂˣ)
    (ht : ∀ (g : L ≃ₐ[F] L) (j : P →ₐ[F] L), t (g.toAlgHom.comp j) = t j) :
    t = fieldTorusDiagonal (F := F) (L := L) (P := P) (t e) := by
  funext j
  obtain ⟨g, hg⟩ := exists_galois_comp_eq e j
  exact hg ▸ ht g e

/-- Unramified Frobenius fixedness away from any finite set of primes already
forces the coordinates of the field torus to be diagonal. -/
theorem fieldTorus_eq_diagonal_of_frobenius_fixed [NumberField F] [NumberField L] [IsGalois F L]
    (e : P →ₐ[F] L) (t : (P →ₐ[F] L) → ℂˣ)
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (ht : ∀ (p : HeightOneSpectrum (RingOfIntegers F)), p ∉ S →
      ∀ (q : HeightOneSpectrum (RingOfIntegers L)), q.asIdeal.LiesOver p.asIdeal →
      Algebra.IsUnramifiedAt (RingOfIntegers F) q.asIdeal →
      ∀ g : L ≃ₐ[F] L, (RingOfIntegers.mapAlgHom g).IsArithFrobAt q.asIdeal →
      ∀ j : P →ₐ[F] L, t (g.toAlgHom.comp j) = t j) :
    t = fieldTorusDiagonal (F := F) (L := L) (P := P) (t e) := by
  apply fieldTorus_eq_diagonal_of_fixed e t
  intro g j
  obtain ⟨p, hp, q, hqp, hq, hg⟩ := chebotarevPrimeRealizationStatement F L g S
  exact ht p hp q hqp hq g hg j

end Langlands.Shimura.KottwitzGlobal
