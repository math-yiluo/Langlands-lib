import Langlands.Representation.IrreducibleLine
import Langlands.Representation.NormalizedIntertwining.Basic
import Langlands.Representation.CuspidalSupport.RefinedCuspidalInductionReduction
import Langlands.Representation.Classification.ImageHeadTransport
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Inductions without blocks

For a block shape without blocks (total rank zero), `I(π, s)` is one-dimensional, hence
irreducible, and the image of every nonzero intertwiner out of it is its irreducible
head.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.QuotientImage

open CategoryTheory GeneralLinear Classification

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- Without blocks, `I(π, s)` is irreducible. -/
theorem isIrreducible_induced_of_length_eq_zero {N : ℕ} {B : BlockShape N}
    (hB : B.length = 0) (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ) :
    letI := T.topology
    Representation.IsIrreducible (induced T B π s).representation := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  have : IsEmpty (Fin B.length) := ⟨fun i => by have := i.isLt; omega⟩
  have hN : N = 0 := by
    rw [← B.sum_eq]
    exact Finset.sum_of_isEmpty _
  have hG : ∀ g : GeneralLinear N F.Carrier, g = 1 := by
    intro g
    ext i j
    exact (Fin.elim0 (hN ▸ i))
  let σ := B.blockTensor (fun i => (twistedBlocks T B π s i).representation)
  have hσ : IsSmooth σ :=
    FiniteTensor.isSmooth_external _ (fun i => (twistedBlocks T B π s i).isSmooth)
  let ev : (induced T B π s) →ₗ[ℂ] PiTensorProduct ℂ (fun i => (twistedBlocks T B π s i : Type _)) :=
    { toFun := fun f => Induction.eval (B.parabolic F.Carrier)
        (twist (T.parabolicHalfModulus B) (σ.comp (B.leviProjection F.Carrier))) f 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    intro f g hfg
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rw [hG x]
    exact hfg
  have hsurj : Function.Surjective ev :=
    CuspidalSupport.normalizedParabolicInduced_eval_surjective T B σ hσ
  let e := (LinearEquiv.ofBijective ev ⟨hinj, hsurj⟩).trans (PiTensorProduct.isEmptyEquiv _)
  exact Representation.isIrreducible_of_complex_finrank_eq_one _
    ((LinearEquiv.finrank_eq e).trans (Module.finrank_self ℂ))

/-- Without blocks, the image of every nonzero intertwiner out of `I(π, s)` is the
irreducible head of `I(π, s)`. -/
theorem isIrreducibleHead_range_of_length_eq_zero {N : ℕ} {B : BlockShape N}
    (hB : B.length = 0) (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ)
    {B' : BlockShape N} (π' : Blocks.{uF, uV} T B') (s' : Fin B'.length → ℂ)
    (A : InducedMap T B π s π' s') (hA : A ≠ 0) :
    letI := T.topology
    IsIrreducibleHead (induced T B π s).representation A.range.toRepresentation := by
  let := T.topology
  have hX := isIrreducible_induced_of_length_eq_zero T hB π s
  let := hX
  have hAi : Function.Injective A :=
    (Representation.IsIrreducible.injective_or_eq_zero A).resolve_right hA
  let q : (induced T B π s).representation.IntertwiningMap A.range.toRepresentation :=
    { toLinearMap := A.toLinearMap.rangeRestrict
      isIntertwining' := by
        intro h
        ext x
        exact congrArg (fun l => l x) (A.isIntertwining' h) }
  have hq : Function.Surjective q := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hqi : Function.Injective q := fun x y hxy => hAi (congrArg Subtype.val hxy)
  have hR : Representation.IsIrreducible A.range.toRepresentation :=
    (isIrreducible_iff_of_equiv (Representation.Equiv.mk (LinearEquiv.ofBijective q.toLinearMap
      ⟨hqi, hq⟩) q.isIntertwining')).mp hX
  refine ⟨hR, q, hq, ?_⟩
  intro W' _ _ π'' hπ'' q' hq'
  have hq'0 : q' ≠ 0 := by
    intro hz
    let := hπ''
    have : Nontrivial W' :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear N F.Carrier)) π''.asModule
    obtain ⟨w, hw⟩ := exists_ne (0 : W')
    obtain ⟨x, rfl⟩ := hq' w
    exact hw (by rw [hz]; rfl)
  have hq'i : Function.Injective q' :=
    (Representation.IsIrreducible.injective_or_eq_zero q').resolve_right hq'0
  rw [LinearMap.ker_eq_bot.mpr hq'i, LinearMap.ker_eq_bot.mpr hqi]

end Langlands.NormalizedIntertwining.QuotientImage
