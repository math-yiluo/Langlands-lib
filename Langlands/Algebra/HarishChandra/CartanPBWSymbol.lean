import Langlands.Algebra.HarishChandra.CartanPBWProjection
import Langlands.Algebra.HarishChandra.SymmetricPolynomialCoordinates
import Langlands.Algebra.EnvelopingPBWSymbol
import Langlands.Algebra.OrderedMonomialBasis

/-! # The associated graded map of Cartan PBW projection -/

noncomputable section

set_option autoImplicit false

open Langlands.Algebra.UniversalEnveloping Langlands.Algebra.SymmetricGrading
open scoped BigOperators

namespace Langlands.Algebra.HarishChandra.SortedWeightBasis

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L} {X : H}
  (B : SortedWeightBasis H X)

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "S" => SymmetricAlgebra ℂ L
local notation "Sₕ" => SymmetricAlgebra ℂ H
local notation "coords" => SymmetricAlgebra.equivMvPolynomial B.b

/-- Polynomial restriction induced by the linear projection onto the Cartan subalgebra. -/
def cartanSymmetricRestriction : S →ₐ[ℂ] Sₕ :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ H).comp B.cartanLieProjection)

@[simp]
theorem cartanSymmetricRestriction_ι (x : L) :
    B.cartanSymmetricRestriction (SymmetricAlgebra.ι ℂ L x) =
      SymmetricAlgebra.ι ℂ H (B.cartanLieProjection x) := by
  rw [cartanSymmetricRestriction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]

private theorem cartanPBWProjection_pbwMonomialBasis (e : Fin B.n →₀ ℕ) :
    B.cartanPBWProjection (pbwMonomialBasis B.b e) =
      B.cartanSymmetricRestriction ((coords).symm (MvPolynomial.monomial e 1)) := by
  have hMonomial : pbwMonomialBasis B.b e = orderedPBWMonomial B.b e := by
    rw [pbwMonomialBasis_apply, Langlands.Archimedean.Kostant.orderedMonomial,
      LieWeightProjection.word_expand_map, orderedPBWMonomial, List.map_ofFn]
    rfl
  let f : Fin B.n → Sₕ := fun i => SymmetricAlgebra.ι ℂ H (B.cartanLieProjection (B.b i))
  have hf : B.cartanSymmetricRestriction.comp (coords).symm.toAlgHom = MvPolynomial.aeval f := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [f]
  rw [hMonomial, B.cartanPBWProjection_monomial]
  change _ = (B.cartanSymmetricRestriction.comp (coords).symm.toAlgHom) (MvPolynomial.monomial e 1)
  rw [hf, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]

/-- The degree component of the Cartan projection restricts the PBW symbol in that degree. -/
theorem component_cartanPBWProjection (d : ℕ) (u : U) :
    component ℂ H d (B.cartanPBWProjection u) =
      B.cartanSymmetricRestriction ((coords).symm (pbwSymbol B.b d u)) := by
  have h : (component ℂ H d).comp B.cartanPBWProjection =
      (B.cartanSymmetricRestriction.toLinearMap.comp (coords).symm.toLinearMap).comp
        (pbwSymbol B.b d) := by
    apply (pbwMonomialBasis B.b).ext
    intro e
    change component ℂ H d (B.cartanPBWProjection (pbwMonomialBasis B.b e)) =
      B.cartanSymmetricRestriction ((coords).symm (pbwSymbol B.b d (pbwMonomialBasis B.b e)))
    have he := SymmetricPolynomialCoordinates.symm_mem_homogeneousSpan B.b
      (MvPolynomial.isHomogeneous_monomial (d := e) (1 : ℂ) rfl)
    rw [B.cartanPBWProjection_pbwMonomialBasis, cartanSymmetricRestriction, component_lift,
      component_of_mem_homogeneousSpan _ _ d he, pbwMonomialBasis_apply, pbwSymbol_orderedMonomial]
    split_ifs <;> simp
  exact LinearMap.congr_fun h u

theorem component_cartanPBWProjection_eq_zero_of_lt {d e : ℕ} (h : e < d)
    {u : U} (hu : u ∈ degreeFiltration ℂ L e) :
    component ℂ H d (B.cartanPBWProjection u) = 0 := by
  rw [B.component_cartanPBWProjection, pbwSymbol_eq_zero_of_lt B.b h hu, map_zero, map_zero]

/-- Cartan projection carries the enveloping degree filtration into the symmetric filtration. -/
theorem cartanPBWProjection_mem_symmetricDegreeFiltration {d : ℕ}
    {u : U} (hu : u ∈ degreeFiltration ℂ L d) :
    B.cartanPBWProjection u ∈ symmetricDegreeFiltration ℂ H d := by
  rw [mem_symmetricDegreeFiltration_iff_components]
  exact fun _ h => B.component_cartanPBWProjection_eq_zero_of_lt h hu

private theorem component_cartanPBWProjection_word (l : List L) :
    component ℂ H l.length (B.cartanPBWProjection (word ℂ L l)) =
      B.cartanSymmetricRestriction ((l.map (SymmetricAlgebra.ι ℂ L)).prod) := by
  have hι : (coords).symm.toLinearMap.comp (pbwLinearPolynomial B.b) = SymmetricAlgebra.ι ℂ L := by
    apply B.b.ext
    intro i
    simp
  rw [B.component_cartanPBWProjection, pbwSymbol_word, map_list_prod, List.map_map]
  congr 2
  exact congrArg (fun f : L → S => l.map f) (funext (LinearMap.congr_fun hι))

/-- In the original homogeneous degree, projection after normalized symmetrization
is the restriction of the symmetric polynomial to the Cartan dual. -/
theorem component_cartanPBWProjection_symmetrize {d : ℕ} {p : S}
    (hp : p ∈ homogeneousSpan ℂ L d) :
    component ℂ H d (B.cartanPBWProjection (symmetricAlgebraSymmetrize ℂ L p)) =
      B.cartanSymmetricRestriction p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l, rfl, rfl⟩ := hp
    rw [← B.component_cartanPBWProjection_word]
    cases l with
    | nil => simp only [List.map_nil, List.prod_nil, symmetricAlgebraSymmetrize_one, word_nil]
    | cons x l =>
      have h := B.component_cartanPBWProjection_eq_zero_of_lt
        (d := (x :: l).length) (e := (x :: l).length - 1) (by simp)
        (symmetricAlgebraSymmetrize_prod_sub_word_mem ℂ L (x :: l))
      rwa [map_sub, map_sub, sub_eq_zero] at h
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add, hp, hq]
  | smul c p _ hp => simp only [map_smul, hp]

end Langlands.Algebra.HarishChandra.SortedWeightBasis
