import Langlands.Endoscopy.CoTempered.MixedNormalized
import Langlands.Representation.Parabolic.InductionExactnessProof
import Langlands.Representation.Aubert.BinaryProductExactnessProof

/-! # Exactness of the two-block pair model in its second block -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.LocalFactor CommonClosure
open scoped TensorProduct

universe u l uU uW

set_option maxHeartbeats 1800000

namespace MixedOperators

section Quotient

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] {W' : Type*} [AddCommGroup W'] [Module ℂ W']
  {I : Representation ℂ G V} {π : Representation ℂ G W} {π' : Representation ℂ G W'}

/-- Two surjective intertwining maps out of one representation with the same kernel identify
their targets: the first isomorphism theorem for both maps. -/
def equivOfKerEq (q : I.IntertwiningMap π) (q' : I.IntertwiningMap π')
    (hq : Function.Surjective q) (hq' : Function.Surjective q')
    (hker : LinearMap.ker q.toLinearMap = LinearMap.ker q'.toLinearMap) : π.Equiv π' :=
  Representation.Equiv.mk
    ((q.toLinearMap.quotKerEquivOfSurjective hq).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans (q'.toLinearMap.quotKerEquivOfSurjective hq')))
    fun g => by
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := hq x
      change (q'.toLinearMap.quotKerEquivOfSurjective hq') (Submodule.quotEquivOfEq _ _ hker
          ((q.toLinearMap.quotKerEquivOfSurjective hq).symm (π g (q.toLinearMap y)))) =
        π' g ((q'.toLinearMap.quotKerEquivOfSurjective hq') (Submodule.quotEquivOfEq _ _ hker
          ((q.toLinearMap.quotKerEquivOfSurjective hq).symm (q.toLinearMap y))))
      rw [show π g (q.toLinearMap y) = q.toLinearMap (I g y) from
          (Representation.IntertwiningMap.isIntertwining I π q g y).symm,
        LinearMap.quotKerEquivOfSurjective_symm_apply,
        LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
        Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk,
        LinearMap.quotKerEquivOfSurjective_apply_mk]
      exact Representation.IntertwiningMap.isIntertwining I π' q' g y

theorem equivOfKerEq_apply (q : I.IntertwiningMap π) (q' : I.IntertwiningMap π')
    (hq : Function.Surjective q) (hq' : Function.Surjective q')
    (hker : LinearMap.ker q.toLinearMap = LinearMap.ker q'.toLinearMap) (y : V) :
    equivOfKerEq q q' hq hq' hker (q y) = q' y := by
  change (q'.toLinearMap.quotKerEquivOfSurjective hq') (Submodule.quotEquivOfEq _ _ hker
      ((q.toLinearMap.quotKerEquivOfSurjective hq).symm (q.toLinearMap y))) = q' y
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

end Quotient

section PairTensor

variable {V₁ : Fin 2 → Type*} {V : Fin 2 → Type*} {V₂ : Fin 2 → Type*}
  [∀ i, AddCommGroup (V₁ i)] [∀ i, Module ℂ (V₁ i)] [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)] [∀ i, AddCommGroup (V₂ i)] [∀ i, Module ℂ (V₂ i)]

/-- A two-factor tensor product of maps `V₁ i → V i → V₂ i` is short exact when the maps of
the first factor are bijective and those of the second factor form a short exact sequence. -/
theorem piTensorMap_pair_exact (u : ∀ i, V₁ i →ₗ[ℂ] V i) (w : ∀ i, V i →ₗ[ℂ] V₂ i)
    (hu₀ : Function.Bijective (u 0)) (hw₀ : Function.Bijective (w 0))
    (hu : Function.Injective (u 1)) (hw : Function.Surjective (w 1))
    (huw : LinearMap.range (u 1) = LinearMap.ker (w 1)) :
    Function.Injective (PiTensorProduct.map u) ∧ Function.Surjective (PiTensorProduct.map w) ∧
      LinearMap.range (PiTensorProduct.map u) = LinearMap.ker (PiTensorProduct.map w) := by
  let e₁ := LinearEquiv.ofBijective (u 0) hu₀
  let e₂ := LinearEquiv.ofBijective (w 0) hw₀
  refine Aubert.BinaryProductExactness.exact_of_equiv
    ((Aubert.BinaryProductExactness.pairSplit V₁).trans
      (TensorProduct.congr e₁ (LinearEquiv.refl ℂ (V₁ 1))))
    (Aubert.BinaryProductExactness.pairSplit V)
    ((Aubert.BinaryProductExactness.pairSplit V₂).trans
      (TensorProduct.congr e₂.symm (LinearEquiv.refl ℂ (V₂ 1))))
    ((u 1).lTensor (V 0)) ((w 1).lTensor (V 0)) _ _ (fun x => ?_) (fun y => ?_)
    (Aubert.BinaryProductExactness.lTensor_exact (V 0) (u 1) (w 1) ⟨hu, hw, huw⟩)
  · rw [Aubert.BinaryProductExactness.pairSplit_map, LinearEquiv.trans_apply]
    generalize Aubert.BinaryProductExactness.pairSplit V₁ x = z
    induction z using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  · rw [LinearEquiv.trans_apply, Aubert.BinaryProductExactness.pairSplit_map]
    generalize Aubert.BinaryProductExactness.pairSplit V y = z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearMap.lTensor_tmul]
      congr 1
      exact e₂.symm_apply_apply a
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end PairTensor

section BlockMaps

universe uF uV

variable {q : ℕ} [Fact q.Prime] {K : PadicField.{uF} q} {T : K.TopologicalData} {N : ℕ}
  {B : GeneralLinear.BlockShape N} {π₁ π π₂ : NormalizedIntertwining.Blocks.{uF, uV} T B}

/-- Normalized induction `i(·)` of blockwise intertwining maps carries a short exact sequence
of block tensor products to a short exact sequence. -/
theorem normalizedProductInducedMap_exact
    (A₁ A A₂ : letI := T.topology
      ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B.size i) K.Carrier))
    (f : letI := T.topology; ∀ i, (A₁ i).representation.IntertwiningMap (A i).representation)
    (g : letI := T.topology; ∀ i, (A i).representation.IntertwiningMap (A₂ i).representation)
    (h : Function.Injective (PiTensorProduct.map fun i => (f i).toLinearMap) ∧
      Function.Surjective (PiTensorProduct.map fun i => (g i).toLinearMap) ∧
      LinearMap.range (PiTensorProduct.map fun i => (f i).toLinearMap) =
        LinearMap.ker (PiTensorProduct.map fun i => (g i).toLinearMap)) :
    letI := T.topology
    Function.Injective (T.normalizedProductInducedMap B f) ∧
      Function.Surjective (T.normalizedProductInducedMap B g) ∧
      LinearMap.range (T.normalizedProductInducedMap B f).toLinearMap =
        LinearMap.ker (T.normalizedProductInducedMap B g).toLinearMap := by
  let := T.topology
  obtain ⟨h₁, h₂, h₃⟩ := Parabolic.normalizedInductionExactness K T B
    (PiTensorProduct ℂ fun i => (A₁ i : Type uV)) (PiTensorProduct ℂ fun i => (A i : Type uV))
    (PiTensorProduct ℂ fun i => (A₂ i : Type uV))
    (B.blockTensor fun i => (A₁ i).representation) (B.blockTensor fun i => (A i).representation)
    (B.blockTensor fun i => (A₂ i).representation)
    (FiniteTensor.externalMap f) (FiniteTensor.externalMap g)
    (FiniteTensor.isSmooth_external _ fun i => (A₁ i).isSmooth)
    (FiniteTensor.isSmooth_external _ fun i => (A i).isSmooth)
    (FiniteTensor.isSmooth_external _ fun i => (A₂ i).isSmooth) h.1 h.2.1 h.2.2
  exact ⟨h₁, h₃, h₂⟩

/-- Normalized induction of blockwise maps at a common parameter `s` carries a short exact
sequence of block tensor products to a short exact sequence. -/
theorem inducedBlockMap_exact
    (a₁ : ∀ i, letI := T.topology; (π₁ i).representation.IntertwiningMap (π i).representation)
    (a₂ : ∀ i, letI := T.topology; (π i).representation.IntertwiningMap (π₂ i).representation)
    (s : Fin B.length → ℂ)
    (h : Function.Injective (PiTensorProduct.map fun i => (a₁ i).toLinearMap) ∧
      Function.Surjective (PiTensorProduct.map fun i => (a₂ i).toLinearMap) ∧
      LinearMap.range (PiTensorProduct.map fun i => (a₁ i).toLinearMap) =
        LinearMap.ker (PiTensorProduct.map fun i => (a₂ i).toLinearMap)) :
    Function.Injective (NormalizedIntertwining.inducedBlockMap a₁ s) ∧
      Function.Surjective (NormalizedIntertwining.inducedBlockMap a₂ s) ∧
      LinearMap.range (NormalizedIntertwining.inducedBlockMap a₁ s).toLinearMap =
        LinearMap.ker (NormalizedIntertwining.inducedBlockMap a₂ s).toLinearMap := by
  let := T.topology
  refine normalizedProductInducedMap_exact (NormalizedIntertwining.twistedBlocks T B π₁ s)
    (NormalizedIntertwining.twistedBlocks T B π s) (NormalizedIntertwining.twistedBlocks T B π₂ s)
    _ _ ?_
  exact h

end BlockMaps

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- The pair model `P × Q` is exact in `Q`: a short exact sequence `Q₁ → Q → Q₂` gives a
short exact sequence `P × Q₁ → P × Q → P × Q₂` of normalized inductions at exponents `0`. -/
theorem pairMap_exact {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    (P : MixedSign.Space.{u, max u l} F E a) {Q₁ Q Q₂ : MixedSign.Space.{u, max u l} F E b}
    (f : letI := (fieldData F E).topology; Q₁.representation.IntertwiningMap Q.representation)
    (g : letI := (fieldData F E).topology; Q.representation.IntertwiningMap Q₂.representation)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap) :
    Function.Injective (pairMap ha hb h P f) ∧ Function.Surjective (pairMap ha hb h P g) ∧
      LinearMap.range (pairMap ha hb h P f).toLinearMap =
        LinearMap.ker (pairMap ha hb h P g).toLinearMap := by
  let := (fieldData F E).topology
  unfold pairMap
  refine inducedBlockMap_exact _ _ _ ?_
  exact piTensorMap_pair_exact _ _ Function.bijective_id Function.bijective_id hf hg hfg

/-- A short exact sequence whose inclusion is an isomorphism `ι` onto `P × Q₁` followed by
the map induced by an injection `f : Q₁ → Q` has quotient `P × Q₂` for every cokernel
`g : Q → Q₂` of `f`, compatibly with the map induced by `g`. -/
theorem exists_equiv_pairModel {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    (P : MixedSign.Space.{u, max u l} F E a) {Q₁ Q Q₂ : MixedSign.Space.{u, max u l} F E b}
    (f : letI := (fieldData F E).topology; Q₁.representation.IntertwiningMap Q.representation)
    (g : letI := (fieldData F E).topology; Q.representation.IntertwiningMap Q₂.representation)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap)
    {U : Type uU} [AddCommGroup U] [Module ℂ U] {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {δ : Representation ℂ (GeneralLinear N E.field) U}
    {π : Representation ℂ (GeneralLinear N E.field) W}
    (ext : letI := (fieldData F E).topology
      MixedTransition.Extension δ (pairModel ha hb h P Q 0 0).representation π)
    (ι : letI := (fieldData F E).topology
      δ.Equiv (pairModel ha hb h P Q₁ 0 0).representation)
    (hj : ∀ x, ext.j x = pairMap ha hb h P f (ι x)) :
    letI := (fieldData F E).topology
    ∃ e : π.Equiv (pairModel ha hb h P Q₂ 0 0).representation,
      ∀ y, e (ext.q y) = pairMap ha hb h P g y := by
  let := (fieldData F E).topology
  obtain ⟨-, hsurj, hex⟩ := pairMap_exact ha hb h P f g hf hg hfg
  have hker : LinearMap.ker ext.q.toLinearMap =
      LinearMap.ker (pairMap ha hb h P g).toLinearMap := by
    rw [← ext.exactness, ← hex]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨ι x, (hj x).symm⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨ι.symm y, (hj (ι.symm y)).trans
        (congrArg (pairMap ha hb h P f) (ι.apply_symm_apply y))⟩
  exact ⟨equivOfKerEq ext.q (pairMap ha hb h P g) ext.surj hsurj hker,
    equivOfKerEq_apply ext.q (pairMap ha hb h P g) ext.surj hsurj hker⟩

end MixedOperators

end Langlands.Endoscopy.CoTempered
