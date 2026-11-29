import Langlands.GroupScheme.Rational.AnisotropicQuadraticTypeAScalarPresentation
import Langlands.GroupScheme.Rational.NumberFieldHermitianMatrixIsotropy
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.TypeE6QuadraticSplitTypeA2

/-! # Quadratic splitting isotropy in the exceptional E series -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.GroupScheme

/-- Over a totally complex number field, a simply connected group split by a
quadratic Galois extension is isotropic if its actual simple roots contain a
pair with Cartan matrix `A₂`. -/
theorem TitsIndexData.not_isAnisotropic_of_quadraticSplit_cartanFaceA2
    {F K : Type u} [Field F] [NumberField F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (a : Fin 2 ↪ d.Vertex)
    (hF : IsTotallyComplex F) (hsc : IsSimplyConnected G)
    (hA : ∀ i j, d.cartan (a i) (a j) = CartanMatrix.A 2 i j)
    (hK : Module.finrank F K = 2)
    (hsplit : HasSplitMaximalTorus ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)) :
    ¬ IsAnisotropic G := by
  intro hG
  obtain ⟨D, j, hj, hscD, p, e, hCartan⟩ :=
    hG.exists_quadraticSplit_typeA2_subgroup_of_cartanFace d a hsc hA hK hsplit
  let : Algebra.IsQuadraticExtension F K := ⟨hK⟩
  let : IsAffineHom D.X.hom := hj.isAffineHom
  let : LocallyOfFiniteType D.X.hom := hj.locallyOfFiniteType
  have hD : IsAnisotropic D := by
    change splitRank D = 0
    exact nonpos_iff_eq_zero.mp ((splitRank_le_of_isClosedSubgroup j hj).trans hG.le)
  obtain ⟨_, ⟨q⟩⟩ :=
    hD.exists_quadratic_typeA_hermitian_presentation hscD p (by decide) e hCartan
  exact (q.not_isAnisotropic_of_totallyComplex hF (by decide)) hD

private def typeEEdge (n : ℕ) (hn : 3 ≤ n) : Fin 2 ↪ Fin n where
  toFun a := ⟨2 * a.val, by have := a.isLt; omega⟩
  inj' a b h := by
    apply Fin.ext
    have he := congrArg Fin.val h
    change 2 * a.val = 2 * b.val at he
    omega

private theorem typeEEdge_cartan (n : ℕ) (hn : 3 ≤ n) (a b : Fin 2) :
    CartanMatrix.E n (typeEEdge n hn a) (typeEEdge n hn b) = CartanMatrix.A 2 a b := by
  have hval (i : Fin 2) : (typeEEdge n hn i).val = 2 * i.val := rfl
  fin_cases a <;> fin_cases b <;>
    simp [CartanMatrix.E, CartanMatrix.A, hval, Fin.ext_iff]

/-- Isotropy over a totally complex number field for a simply connected
group of numbered Cartan matrix `E n` split by a quadratic Galois extension.
The range of `n` includes the three exceptional types `E₆`, `E₇` and `E₈`. -/
def NumberFieldTotallyComplexTypeEQuadraticSplitIsotropyStatement : Prop :=
  ∀ (F K : Type u) [Field F] [NumberField F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K], IsTotallyComplex F → Module.finrank F K = 2 →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (n : ℕ) (e : d.Vertex ≃ Fin n),
      3 ≤ n → IsSimplyConnected G →
      (∀ a b, d.cartan a b = CartanMatrix.E n (e a) (e b)) →
      HasSplitMaximalTorus ((GroupScheme.baseChange (algebraBaseMap F K)).obj G) →
      ¬ IsAnisotropic G

theorem numberFieldTotallyComplexTypeEQuadraticSplitIsotropy :
    NumberFieldTotallyComplexTypeEQuadraticSplitIsotropyStatement.{u} := by
  intro F K _ _ _ _ _ _ hF hK G _ _ d n e hn hsc hE hsplit
  let a := (typeEEdge n hn).trans e.symm.toEmbedding
  refine d.not_isAnisotropic_of_quadraticSplit_cartanFaceA2 a hF hsc ?_ hK hsplit
  intro i j
  rw [hE]
  simpa only [a, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, e.apply_symm_apply] using
    typeEEdge_cartan n hn i j

end Langlands.GroupScheme
