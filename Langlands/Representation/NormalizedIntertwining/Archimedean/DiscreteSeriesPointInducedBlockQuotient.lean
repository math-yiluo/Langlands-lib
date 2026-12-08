import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCompactQuotients
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesContinuation

/-!
# Induction of block quotient maps

The Levi transfer of block quotient maps is a surjective Harish-Chandra map
on normalized inductions with a fixed map on the compact charts.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π π' : Blocks F B}

/-- A Harish-Chandra map between coefficient blocks of the same rank. -/
abbrev BlockCoefficientMap {n : ℕ} (a b : Block F n) :=
  ↥(HarishChandraPair.coefficientIntertwiners a.gkRep a.gkLie b.gkRep b.gkLie)

/-- The extension of a block coefficient map to the ambient function spaces. -/
def extendBlockCoefficientMap (T : ∀ i, BlockCoefficientMap (π i) (π' i)) (i : Fin B.length) :
    (GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ] (GeneralLinear (B.size i) F → ℂ) :=
  extendLinear (π i).KFinite ((π' i).KFinite.subtype ∘ₗ (T i).val)

theorem extendBlockCoefficientMap_apply (T : ∀ i, BlockCoefficientMap (π i) (π' i)) (i : Fin B.length)
    (f : (π i).KFinite) : extendBlockCoefficientMap T i f.val = ((T i).val f).val :=
  extendLinear_apply _ _ f

private theorem block_translate {d : ℕ} {π : Block F d} (k : unitaryCompact F d)
    (f : π.KFinite) : (π.gkRep (unitaryCompactMatrix F d k) f).val = (fun x => f.val (x * k.val)) := by
  change Whittaker.rightTranslation ℂ (GeneralLinear d F)
    (Unitary.toUnits (unitaryCompactMatrix F d k)) f.val = _
  rw [toUnits_unitaryCompactMatrix]
  rfl

private theorem block_derivative {d : ℕ} {π : Block F d} (Y : Matrix (Fin d) (Fin d) F)
    (f : π.KFinite) : (π.gkLie (1 ⊗ₜ Y) f).val = rightDerivative (matrixModel F d) Y f.val :=
  kFiniteLie_one_tmul_apply_coe _ _ _ _ Y f

private def quotientTransferData (T : ∀ i, BlockCoefficientMap (π i) (π' i))
    (s : Fin B.length → ℂ) : TransferData F B s (fun i => (π' i).KFinite) where
  S := inducedKFinite π s
  U := fun i => (π i).KFinite
  L := extendBlockCoefficientMap T
  smooth _ hf := hf.1.1
  translate _ hf k hk := rightTranslation_mem_kFiniteFunctions (inducedSpace π s) _
    (fun q _ _ hg => rightTranslation_mem_inducedSpace hg q) hf hk
  derivative f hf X := by
    have h := (inducedLie π s (1 ⊗ₜ X) ⟨f, hf⟩).property
    rw [inducedLie, kFiniteLie_one_tmul_apply_coe] at h
    exact h
  invariant _ hf := (hf.1.2 []).1
  finite _ hf := (mem_kFiniteVectors_iff _ _ _).mp hf.2
  slice_mem f hf := (kFiniteLeviProduct_eq_leviSpan π).le (slice_mem_kFiniteLeviProduct ⟨f, hf⟩ 1)
  smooth_U i f hf := (π i).smooth f hf.1
  smooth_V i f hf := (π' i).smooth f hf.1
  mem_L i f hf := by
    rw [extendBlockCoefficientMap_apply T i ⟨f, hf⟩]
    exact ((T i).val ⟨f, hf⟩).property
  translate_L i f hf k hk := by
    let b : (π i).KFinite := ⟨f, hf⟩
    let q := unitaryCompactMatrix F (B.size i) ⟨k, hk⟩
    have he := (HarishChandraPair.mem_coefficientIntertwiners.mp (T i).property).1 q b
    rw [← block_translate ⟨k, hk⟩ b, extendBlockCoefficientMap_apply,
      extendBlockCoefficientMap_apply T i b, he, block_translate]
  derivative_L i f hf Y := by
    let b : (π i).KFinite := ⟨f, hf⟩
    have he := (HarishChandraPair.mem_coefficientIntertwiners.mp (T i).property).2 (1 ⊗ₜ Y) b
    rw [← block_derivative Y b, extendBlockCoefficientMap_apply,
      extendBlockCoefficientMap_apply T i b, he, block_derivative]

/-- The normalized induction of block coefficient maps, given by Levi transfer. -/
def inducedBlockCoefficientMap (κ : CompactFactor F N) (T : ∀ i, BlockCoefficientMap (π i) (π' i))
    (s : Fin B.length → ℂ) : InducedMap π s π' s := by
  let D := quotientTransferData T s
  let A := (D.transfer κ).restrict (fun _ hf => D.transfer_mem_inducedKFinite κ hf)
  refine ⟨A, mem_coefficientIntertwiners_of_real A (fun q f => ?_) (fun X f => ?_)⟩
  · apply Subtype.ext
    change D.transfer κ (Whittaker.rightTranslation ℂ (GeneralLinear N F) (Unitary.toUnits q) f.val) =
      Whittaker.rightTranslation ℂ (GeneralLinear N F) (Unitary.toUnits q) (D.transfer κ f.val)
    exact D.transfer_rightTranslation κ f.property q.property
  · apply Subtype.ext
    change D.transfer κ (inducedLie π s (1 ⊗ₜ X) f).val = (inducedLie π' s (1 ⊗ₜ X) (A f)).val
    rw [inducedLie, inducedLie, kFiniteLie_one_tmul_apply_coe, kFiniteLie_one_tmul_apply_coe]
    exact (D.transfer_rightDerivative κ f.property X).symm

theorem inducedBlockCoefficientMap_compactRestriction (κ : CompactFactor F N)
    (T : ∀ i, BlockCoefficientMap (π i) (π' i)) (s : Fin B.length → ℂ)
    (f : inducedKFinite π s) (k : unitaryCompact F N) :
    compactRestriction ((inducedBlockCoefficientMap κ T s).val f) k =
      tensorOp (extendBlockCoefficientMap T) (compactRestriction f k) :=
  (quotientTransferData T s).slice_transfer_of_mem κ f.property k.property

/-- The map induced by surjective block coefficient maps is surjective. -/
def InducedBlockQuotientFor (F : Type) [RCLike F] : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (κ : CompactFactor F N) (π π' : Blocks F B)
    (T : ∀ i, BlockCoefficientMap (π i) (π' i)), (∀ i, Function.Surjective (T i).val) →
    ∀ s : Fin B.length → ℂ, Function.Surjective (inducedBlockCoefficientMap κ T s).val

theorem inducedBlockQuotientFor_of_compact (hQ : CompactInducedQuotientsFor F) : InducedBlockQuotientFor F := by
  intro N B κ π π' T hT s f
  let q (i : Fin B.length) : (π i).gkRep.IntertwiningMap (π' i).gkRep :=
    (T i).val.intertwiningMap_of_isIntertwiningMap _ _
      (HarishChandraPair.mem_coefficientIntertwiners.mp (T i).property).1
  obtain ⟨g, hg⟩ := hQ N B π π' s s q hT f
  refine ⟨g, compactRestriction_injective s (funext fun k => ?_)⟩
  rw [inducedBlockCoefficientMap_compactRestriction]
  exact congrArg (fun u : (compactLeviProductRep π').coindV (compactLeviInclusion B) =>
    (u.val k).val) hg

/-- Exactness on block quotients over the real and complex fields. -/
def InducedBlockQuotientStatement : Prop := InducedBlockQuotientFor ℝ ∧ InducedBlockQuotientFor ℂ

theorem inducedBlockQuotient : InducedBlockQuotientStatement :=
  ⟨inducedBlockQuotientFor_of_compact compactInducedQuotients.1,
    inducedBlockQuotientFor_of_compact compactInducedQuotients.2⟩

end Langlands.NormalizedIntertwining.Archimedean
