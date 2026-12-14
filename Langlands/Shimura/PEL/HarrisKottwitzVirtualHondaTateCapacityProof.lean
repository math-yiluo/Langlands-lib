import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateCapacity
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateProjectiveProof
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith

/-! # Fiber dimensions from an injection of endomorphism spaces -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

private def fibers (B U : Type) [CommRing B] [IsArtinianRing B] [IsReduced B]
    [AddCommGroup U] [Module B U] :
    U ≃ₗ[B] ∀ i : MaximalSpectrum B, (B ⧸ i.asIdeal) ⊗[B] U := by
  classical
  let := Fintype.ofFinite (MaximalSpectrum B)
  exact (TensorProduct.lid B U).symm.trans <|
    ((IsArtinianRing.equivPi B).toLinearEquiv.rTensor U).trans <|
    TensorProduct.piLeft B U (fun i : MaximalSpectrum B => B ⧸ i.asIdeal)

private theorem fiberEmbedding {B U V : Type} [CommRing B] [IsSemisimpleRing B]
    [AddCommGroup U] [Module B U] [Module.Finite B U]
    [AddCommGroup V] [Module B V] [Module.Finite B V]
    (f : Module.End B U →ₗ[B] Module.End B V) (hf : Function.Injective f)
    (W : Type) [Field W] [Algebra B W] :
    ∃ g : W ⊗[B] U →ₗ[B] W ⊗[B] V, Function.Injective g := by
  have := Module.projective_of_isSemisimpleRing B W
  have := Module.projective_of_isSemisimpleRing B U
  have := Module.projective_of_isSemisimpleRing B V
  let e := AlgEquiv.ofBijective (LinearMap.tensorProductEnd B W U) (virtualProjectiveEnd B W U)
  let d := AlgEquiv.ofBijective (LinearMap.tensorProductEnd B W V) (virtualProjectiveEnd B W V)
  let G := d.toLinearEquiv.toLinearMap.comp ((f.baseChange W).comp e.symm.toLinearEquiv.toLinearMap)
  have hi : Function.Injective (f.baseChange W) := Module.Flat.lTensor_preserves_injective_linearMap f hf
  have h := LinearMap.finrank_le_finrank_of_injective (f := G)
    (d.injective.comp (hi.comp e.symm.injective))
  simp only [Module.End, Module.finrank_linearMap] at h
  have le : Module.finrank W (W ⊗[B] U) ≤ Module.finrank W (W ⊗[B] V) := by nlinarith
  obtain ⟨g, hg⟩ := finrank_le_iff_exists_linearMap.mp le
  exact ⟨g.restrictScalars B, hg⟩

theorem virtualEndEmbedding {B U V : Type} [CommRing B] [IsArtinianRing B] [IsReduced B]
    [AddCommGroup U] [Module B U] [Module.Finite B U]
    [AddCommGroup V] [Module B V] [Module.Finite B V]
    (f : Module.End B U →ₗ[B] Module.End B V) : VirtualEndEmbeddingStatement f := by
  intro hf
  have := IsArtinianRing.isSemisimpleRing_of_isReduced B
  have ex (i : MaximalSpectrum B) : ∃ g : (B ⧸ i.asIdeal) ⊗[B] U →ₗ[B]
      (B ⧸ i.asIdeal) ⊗[B] V, Function.Injective g := by
    let := Ideal.Quotient.field i.asIdeal
    exact fiberEmbedding f hf (B ⧸ i.asIdeal)
  choose g hg using ex
  let G := LinearMap.piMap g
  have h : Function.Injective G := fun _ _ e => funext fun i => hg i (congrFun e i)
  exact ⟨(fibers B V).symm.toLinearMap.comp (G.comp (fibers B U).toLinearMap),
    (fibers B V).symm.injective.comp (h.comp (fibers B U).injective)⟩

end Langlands.Shimura.PEL.KottwitzPointCount
