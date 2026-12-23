import Langlands.GroupScheme.AffineWeilEmbeddingProduct
import Langlands.GroupScheme.Torus.Products

/-! # Weil restriction of a torus along a finite separable extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.AffineWeil

/-- The Weil restriction of an affine torus along a finite separable field extension `K/k` is
a torus over `k`. -/
theorem isTorus_restriction (k K : Type u) [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [Algebra.IsSeparable k K]
    (T : GroupScheme (Spec (CommRingCat.of K))) [IsAffine T.X.left]
    [LocallyOfFiniteType T.X.hom] (hT : IsTorus T) :
    IsTorus (groupScheme k K T) := by
  let Ω := AlgebraicClosure k
  have hsplit : ∀ x : K, ((minpoly k x).map (algebraMap k Ω)).Splits :=
    fun _ => IsAlgClosed.splits _
  have hfac : ∀ τ : K →ₐ[k] Ω,
      IsTorus ((GroupScheme.baseChange (Spec.map (CommRingCat.ofHom τ.toRingHom))).obj T) := by
    intro τ
    let : Algebra K Ω := τ.toRingHom.toAlgebra
    exact hT.baseChange (K := Ω)
  have hprod := IsTorus.pi _ hfac
  have hbase := IsTorus.of_iso (embeddingProductIso k K Ω hsplit T) hprod
  exact IsTorus.of_baseChange (K := Ω) hbase

end Langlands.GroupScheme.AffineWeil
