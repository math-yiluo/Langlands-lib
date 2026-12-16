import Langlands.Ngo.LinearSpringer.SpectralOrder
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The generic fibre of a monogenic spectral order -/

noncomputable section

namespace Langlands.Ngo.LinearSpringer

open scoped TensorProduct
open Polynomial

universe u

/-- A monic separable equation defines an étale algebra, including reducible equations. -/
theorem etale_adjoinRoot {R : Type u} [CommRing R] {f : Polynomial R}
    (hf : f.Monic) (hs : f.Separable) : Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨a, b, hab⟩ := hs
  let P : StandardEtalePair R := ⟨f, hf, 1, b, a, 0, by
    simpa only [pow_zero, mul_comm, add_comm] using hab⟩
  have e : P.Ring ≃ₐ[R] Localization.Away (AdjoinRoot.mk f 1) := P.equivAwayAdjoinRoot
  have hu : IsUnit (AdjoinRoot.mk f 1) := by simp
  exact Algebra.Etale.of_equiv (e.trans ((IsLocalization.atUnit _ _ _ hu).symm.restrictScalars R))

variable {K : Type u} [Field K] (P : Polynomial (PowerSeries K))

@[simp] theorem orderMap_root : orderMap P (AdjoinRoot.root P) =
    AdjoinRoot.root (genericPolynomial P) := by
  exact AdjoinRoot.map_root (algebraMap (PowerSeries K) (LaurentSeries K)) P _ dvd_rfl

/-- The structural maps in the generic fibre. -/
theorem spectralOrder : SpectralOrderStatement.{u} := by
  intro k _ f hf _ hs
  let O := PowerSeries k
  let F := LaurentSeries k
  have hm : (genericPolynomial f).Monic := hf.map _
  have hB : Module.finrank O (B f) = f.natDegree := (AdjoinRoot.powerBasis' hf).finrank
  have hE : Module.finrank F (E f) = f.natDegree := by
    exact (AdjoinRoot.powerBasis' hm).finrank.trans (hf.natDegree_map _)
  have hfin := hf.finite_adjoinRoot
  have hfree := hf.free_adjoinRoot
  have := hm.finite_adjoinRoot
  let g : F ⊗[O] B f →ₐ[F] E f := Algebra.TensorProduct.lift
    (Algebra.ofId F (E f)) (orderMap f) (fun _ _ ↦ Commute.all _ _)
  have hg (x : B f) : g (1 ⊗ₜ[O] x) = orderMap f x := by
    simp [g, Algebra.TensorProduct.lift_tmul]
  have hsur : Function.Surjective g := by
    intro y
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨aeval (1 ⊗ₜ[O] AdjoinRoot.root f : F ⊗[O] B f) q, ?_⟩
    rw [← aeval_algHom_apply, hg, orderMap_root, AdjoinRoot.aeval_eq]
  have hi : Function.Injective g := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := g.toLinearMap) (by rw [Module.finrank_baseChange, hB, hE])).mpr
    exact hsur
  have hmap : Function.Injective (orderMap f) := by
    intro a b hab
    apply Algebra.TensorProduct.includeRight_injective (B := B f) (IsFractionRing.injective O F)
    apply hi
    change g (1 ⊗ₜ[O] a) = g (1 ⊗ₜ[O] b)
    rw [hg, hg, hab]
  refine ⟨hfin, hfree, hB, hmap, ⟨AlgEquiv.ofBijective g ⟨hi, hsur⟩, hg⟩, hE,
    etale_adjoinRoot hm hs, fun a b h ↦ hmap (congrArg Subtype.val h), ?_⟩
  let := (orderMap f).toAlgebra
  have : IsScalarTower O (B f) (E f) := IsScalarTower.of_algebraMap_eq fun r ↦
    ((orderMap f).commutes r).symm
  intro x
  exact ⟨fun h ↦ IsIntegral.tower_top (R := O) h, fun h ↦ isIntegral_trans x h⟩

end Langlands.Ngo.LinearSpringer
