import Langlands.Representation.NormalizedIntertwining.SegmentRunSwapMove
import Langlands.Representation.NormalizedIntertwining.EmbeddedImageTransfer
import Langlands.Representation.NormalizedIntertwining.RestrictedCocycle

/-!
# The swap move for abstract refined data

Helpers for the swap move stated for an abstract coarse datum with a transport to a permuted
segment datum.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section Affine

variable {N : ℕ} (C : BlockShape N) (S : BlockRefinement C) (v : ∀ g, Fin (S g).length → ℝ)
  {κ : Type} [Fintype κ] (μ : (κ → ℂ) → Fin C.length → ℂ) (c : Fin C.length → ℂ)
  (nμ : Fin C.length → κ → ℤ) (hμ : ∀ t, μ t = fun g => c g + ∑ i, (nμ g i : ℂ) * t i)

include hμ in
theorem refinedParameter_comp_affine (t : κ → ℂ) :
    refinedParameter C S v (μ t) = fun q =>
      (((v ((C.flattenBlockEquiv S).symm q).1 ((C.flattenBlockEquiv S).symm q).2 : ℝ) : ℂ) +
        c ((C.flattenBlockEquiv S).symm q).1) +
        ∑ i, (nμ ((C.flattenBlockEquiv S).symm q).1 i : ℂ) * t i := by
  funext q
  simp only [refinedParameter, hμ t]
  ring

end Affine

section PermutedTarget

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData} {N : ℕ}
  {κ : Type}

theorem permutedShape_heq_of_heq {D D' : BlockShape N} (h : D = D')
    {ρ : Equiv.Perm (Fin D.length)} {ρ' : Equiv.Perm (Fin D'.length)} (hρ : HEq ρ ρ') :
    permutedShape D ρ = permutedShape D' ρ' := by
  subst h
  cases hρ
  rfl

theorem permutedBlocks_heq_of_heq {D D' : BlockShape N} (h : D = D')
    {π : Blocks.{uF, uV} T D} {π' : Blocks.{uF, uV} T D'} (hπ : HEq π π')
    {ρ : Equiv.Perm (Fin D.length)} {ρ' : Equiv.Perm (Fin D'.length)} (hρ : HEq ρ ρ') :
    HEq (permutedBlocks ρ π) (permutedBlocks ρ' π') := by
  subst h
  cases hπ
  cases hρ
  rfl

theorem permutedParameter_heq_of_heq {D D' : BlockShape N} (h : D = D')
    {s : Fin D.length → ℂ} {s' : Fin D'.length → ℂ} (hs : HEq s s')
    {ρ : Equiv.Perm (Fin D.length)} {ρ' : Equiv.Perm (Fin D'.length)} (hρ : HEq ρ ρ') :
    HEq (permutedParameter ρ s) (permutedParameter ρ' s') := by
  subst h
  cases hs
  cases hρ
  rfl

theorem permutedParameterFun_heq_of_heq {D D' : BlockShape N} (h : D = D')
    {s : (κ → ℂ) → Fin D.length → ℂ} {s' : (κ → ℂ) → Fin D'.length → ℂ} (hs : HEq s s')
    {ρ : Equiv.Perm (Fin D.length)} {ρ' : Equiv.Perm (Fin D'.length)} (hρ : HEq ρ ρ') :
    HEq (fun t => permutedParameter ρ (s t)) (fun t => permutedParameter ρ' (s' t)) := by
  subst h
  cases hs
  cases hρ
  rfl


end PermutedTarget

section Charts

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData) {N : ℕ}
  (C : BlockShape N) (S : BlockRefinement C) (δ : ∀ g, Blocks.{uF, max uF uV} T (S g))
  (v : ∀ g, Fin (S g).length → ℝ) {J : Blocks.{uF, max uF uV} T C}
  (ι : ∀ g, letI := T.topology;
    (J g).representation.IntertwiningMap (T.twistedProductInduced (S g) (δ g) (v g)).representation)
  (σ : Equiv.Perm (Fin C.length))

/-- The chart map of the refined embedding `refinementSourceEquiv ∘ Ind ι`. -/
def srcEmbChart :
    CompactChart T C J →ₗ[ℂ] CompactChart T (C.flatten S) (Parabolic.flattenedSmoothFamily F T C S δ) :=
  (mapCompactChart (refinementCoefficientEval.{uF, max uF uV} T C S (refinedBlocks T C S δ v) δ v
    (fun _ => Iso.refl _))).comp (compactBlockMap (π' := refinedBlocks T C S δ v) ι)

theorem compactRestriction_srcEmb (s : Fin C.length → ℂ) (x : induced T C J s) :
    compactRestriction (refinementSourceEquiv T C S (refinedBlocks T C S δ v) δ v s
        (fun _ => Iso.refl _)
        (inducedBlockMap (B := C) (π := J) (π' := refinedBlocks T C S δ v) ι s x)) =
      srcEmbChart.{uF, uV} T C S δ v ι (compactRestriction x) :=
  compactRestriction_refinementSourceEquiv.{uF, max uF uV} T C S (refinedBlocks T C S δ v) δ v
    (fun _ => Iso.refl _) s _

theorem srcEmb_injective (hι : ∀ g, Function.Injective (ι g)) (s : Fin C.length → ℂ) :
    Function.Injective (fun x : induced T C J s =>
      refinementSourceEquiv T C S (refinedBlocks T C S δ v) δ v s (fun _ => Iso.refl _)
        (inducedBlockMap (B := C) (π := J) (π' := refinedBlocks T C S δ v) ι s x)) :=
  letI := T.topology
  (refinementSourceEquiv T C S (refinedBlocks T C S δ v) δ v s (fun _ => Iso.refl _)).injective.comp
    (inducedBlockMap_injective (B := C) (π := J) (π' := refinedBlocks T C S δ v) ι hι s)

/-- The chart map of the target embedding `refinementTargetEquiv ∘ Ind (ι ∘ σ⁻¹)`. -/
def tgtEmbChart :
    CompactChart T (permutedShape C σ) (permutedBlocks σ J) →ₗ[ℂ]
      CompactChart T (permutedShape (C.flatten S) (refinedPermutation C S σ))
        (permutedBlocks (refinedPermutation C S σ) (Parabolic.flattenedSmoothFamily F T C S δ)) :=
  (mapCompactChart (refinementTargetCoefficientEval.{uF, max uF uV} T C S σ
    (refinedBlocks T C S δ v) δ v (fun _ => Iso.refl _))).comp
    (compactBlockMap (π := permutedBlocks σ J) (π' := permutedBlocks σ (refinedBlocks T C S δ v))
      (fun i => ι (σ⁻¹ i)))

theorem compactRestriction_tgtEmb (s : Fin C.length → ℂ)
    (x : induced T (permutedShape C σ) (permutedBlocks σ J) (permutedParameter σ s)) :
    compactRestriction (refinementTargetEquiv.{uF, max uF uV} T C S σ (refinedBlocks T C S δ v)
        δ v s (fun _ => Iso.refl _)
        (inducedBlockMap (B := permutedShape C σ) (π := permutedBlocks σ J)
          (π' := permutedBlocks σ (refinedBlocks T C S δ v)) (fun i => ι (σ⁻¹ i))
          (permutedParameter σ s) x)) =
      tgtEmbChart.{uF, uV} T C S δ v ι σ (compactRestriction x) :=
  compactRestriction_refinementTargetEquiv.{uF, max uF uV} T C S σ (refinedBlocks T C S δ v) δ v
    (fun _ => Iso.refl _) s _

end Charts

section GenericHmove

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} {C : BlockShape N} {S : BlockRefinement C}
  {J : Blocks.{uF, max uF uV} F.canonicalTopologicalData C}
  {δ : ∀ i, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S i)}
  {v : ∀ i, Fin (S i).length → ℝ} {κ : Type} [Fintype κ]

set_option maxHeartbeats 1000000 in
/-- The cleared identity of the swap move along an affine map `μ` of coarse parameters. -/
theorem swap_hmove_generic
    (hδ : ∀ i j, letI := F.canonicalTopologicalData.topology; IsAdmissible (δ i j).representation)
    (hPair : HasRefinedPairPolynomials.{uF, uV} F ψ ν C S J δ v)
    (ι : ∀ i, letI := F.canonicalTopologicalData.topology
      (J i).representation.IntertwiningMap
        (F.canonicalTopologicalData.twistedProductInduced (S i) (δ i) (v i)).representation)
    (σ : Equiv.Perm (Fin C.length))
    (Q : RationalFamily J (permutedBlocks σ J) id (permutedParameter σ))
    (hQ : IsNormalizedPresentation F ψ ν σ J Q)
    (P₀ : RationalFamily (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData C S δ)
      (permutedBlocks (refinedPermutation C S σ)
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData C S δ)) id
      (permutedParameter (refinedPermutation C S σ)))
    (hP₀ : IsNormalizedPresentation F ψ ν (refinedPermutation C S σ)
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData C S δ) P₀)
    (μ : (κ → ℂ) → Fin C.length → ℂ) (c : Fin C.length → ℂ) (nμ : Fin C.length → κ → ℤ)
    (hμ : ∀ t, μ t = fun g => c g + ∑ i, (nμ g i : ℂ) * t i)
    (s₀ : κ → ℂ) (hP₀reg : P₀.IsRegularAt (refinedParameter C S v (μ s₀)))
    (t₀ : κ → ℂ) (hQreg : Q.IsRegularAt (μ t₀)) :
    let T := F.canonicalTopologicalData
    let Y : Blocks.{uF, max uF uV} T C := fun i => T.twistedProductInduced (S i) (δ i) (v i)
    ∃ a b : RegularFunction T κ, (∀ t, regularEval T a t ≠ 0) ∧ (∀ t, regularEval T b t ≠ 0) ∧
      ∀ t,
        (regularEval T a t * (P₀.affineRestrict (fun t => refinedParameter C S v (μ t)) _ _
            (refinedParameter_comp_affine C S v μ c nμ hμ) ⟨s₀, hP₀reg⟩).denAt t) •
          ((refinementTargetEquiv T C S σ Y δ v (μ t) (fun _ => Iso.refl _)).toIntertwiningMap.comp
            (inducedBlockMap (B := permutedShape C σ) (π := permutedBlocks σ J)
              (π' := permutedBlocks σ Y) (fun i => ι (σ⁻¹ i)) (permutedParameter σ (μ t)))).comp
            ((Q.affineRestrict μ c nμ hμ ⟨t₀, hQreg⟩).num t) =
        (regularEval T b t * (Q.affineRestrict μ c nμ hμ ⟨t₀, hQreg⟩).denAt t) •
          ((P₀.affineRestrict (fun t => refinedParameter C S v (μ t)) _ _
            (refinedParameter_comp_affine C S v μ c nμ hμ) ⟨s₀, hP₀reg⟩).num t).comp
            ((refinementSourceEquiv T C S Y δ v (μ t) (fun _ => Iso.refl _)).toIntertwiningMap.comp
              (inducedBlockMap (T := T) (B := C) (π := J) (π' := Y) ι (μ t))) := by
  intro T Y
  obtain ⟨a, b, ha, hb, h⟩ := refinedSubblock_cleared_eq_of_full.{uF, uV} ψ ν hδ hPair ι σ Q hQ P₀
    hP₀ (μ s₀) hP₀reg
  refine ⟨affineRegularPullback T c nμ a, affineRegularPullback T c nμ b, fun t => ?_,
    fun t => ?_, fun t => ?_⟩
  · rw [regularEval_affineRegularPullback, ← hμ]
    exact ha _
  · rw [regularEval_affineRegularPullback, ← hμ]
    exact hb _
  · rw [RationalFamily.denAt_affineRestrict, RationalFamily.denAt_affineRestrict,
      regularEval_affineRegularPullback, regularEval_affineRegularPullback, ← hμ]
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    exact h (μ t) f

end GenericHmove

section GenericCocycle

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} {κ : Type} [Fintype κ]

set_option maxHeartbeats 1000000 in
/-- The cocycle identity for presentations transported to an equal intermediate datum. -/
theorem swap_hcoc_generic (hC : NormalizedCocycleStatement.{uF, uV})
    {B₀ : BlockShape N} (π₀ : Blocks.{uF, max uF uV} F.canonicalTopologicalData B₀)
    (hπ₀ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π₀ i).representation ∧ (π₀ i).IsAdmissible)
    (y : Equiv.Perm (Fin B₀.length)) (τ : Equiv.Perm (Fin (permutedShape B₀ y).length))
    (θ : (κ → ℂ) → Fin B₀.length → ℂ)
    (X : RationalFamily π₀ (permutedBlocks y π₀) θ (fun t => permutedParameter y (θ t)))
    (hX : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν y π₀) θ X)
    (Z : RationalFamily π₀
      (permutedBlocks ((show Equiv.Perm (Fin B₀.length) from τ) * y) π₀) θ
      (fun t => permutedParameter ((show Equiv.Perm (Fin B₀.length) from τ) * y) (θ t)))
    (hZ : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
      ((show Equiv.Perm (Fin B₀.length) from τ) * y) π₀) θ Z)
    {D : BlockShape N} (ρ : Equiv.Perm (Fin D.length))
    (πD : Blocks.{uF, max uF uV} F.canonicalTopologicalData D)
    (θD : (κ → ℂ) → Fin D.length → ℂ)
    (Y : RationalFamily πD (permutedBlocks ρ πD) θD (fun t => permutedParameter ρ (θD t)))
    (hY : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν ρ πD) θD Y)
    (hB : D = permutedShape B₀ y) (hπ : HEq πD (permutedBlocks y π₀))
    (hθ : HEq θD (fun t => permutedParameter y (θ t))) (hρ : HEq ρ τ)
    (X' : RationalFamily π₀ πD θ θD) (hX' : HEq X X')
    (Z' : RationalFamily π₀ (permutedBlocks ρ πD) θ (fun t => permutedParameter ρ (θD t)))
    (hZ' : HEq Z Z') (t : κ → ℂ) :
    Z'.denAt t • (Y.num t).comp (X'.num t) = (X'.denAt t * Y.denAt t) • Z'.num t := by
  obtain ⟨Y', hY', hYY'⟩ := exists_restrictedPresentation_heq.{uF, uV} ψ ν hB hπ hρ hθ Y hY
  have hc := restrictedCocycle hC ψ ν π₀ hπ₀ y (show Equiv.Perm (Fin B₀.length) from τ) θ X Y' Z
    hX hY' hZ t
  exact cleared_comp_heq hB.symm (permutedShape_heq_of_heq hB hρ).symm hπ.symm
    (permutedBlocks_heq_of_heq hB hπ hρ).symm hθ.symm
    (permutedParameterFun_heq_of_heq hB hθ hρ).symm hX' hYY'.symm hZ' t hc

end GenericCocycle

section GenericMove

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} {κ : Type} [Fintype κ]

theorem RationalFamily.heq_value
    {B₁ B₂ B₁' B₂' : BlockShape N} (hB : B₁ = B₂) (hB' : B₁' = B₂')
    {π₁ : Blocks.{uF, uV} F.canonicalTopologicalData B₁}
    {π₂ : Blocks.{uF, uV} F.canonicalTopologicalData B₂} (hπ : HEq π₁ π₂)
    {π₁' : Blocks.{uF, uV} F.canonicalTopologicalData B₁'}
    {π₂' : Blocks.{uF, uV} F.canonicalTopologicalData B₂'} (hπ' : HEq π₁' π₂')
    {θ₁ : (κ → ℂ) → Fin B₁.length → ℂ} {θ₂ : (κ → ℂ) → Fin B₂.length → ℂ} (hθ : HEq θ₁ θ₂)
    {θ₁' : (κ → ℂ) → Fin B₁'.length → ℂ} {θ₂' : (κ → ℂ) → Fin B₂'.length → ℂ}
    (hθ' : HEq θ₁' θ₂')
    {P₁ : RationalFamily π₁ π₁' θ₁ θ₁'} {P₂ : RationalFamily π₂ π₂' θ₂ θ₂'} (hP : HEq P₁ P₂)
    (t : κ → ℂ) {x₁ : induced F.canonicalTopologicalData B₁ π₁ (θ₁ t)}
    {x₂ : induced F.canonicalTopologicalData B₂ π₂ (θ₂ t)} (hx : HEq x₁ x₂) :
    HEq (P₁.value t x₁) (P₂.value t x₂) := by
  subst hB hB'
  cases hπ
  cases hπ'
  cases hθ
  cases hθ'
  cases hP
  cases hx
  rfl

local notation "𝕋" => F.canonicalTopologicalData

set_option maxHeartbeats 4000000 in
/-- The swap move for abstract refined data: if the numerators of `N(y, π₀)` take values in, and
its value at `t₀` covers, the image of the refined embedding of the item blocks, then the same
holds for `N(τ y, π₀)` and the target embedding of the swapped item blocks. -/
theorem swapMove_generic (hC : NormalizedCocycleStatement.{uF, uV})
    {B₀ : BlockShape N} (π₀ : Blocks.{uF, max uF uV} 𝕋 B₀)
    (hπ₀ : ∀ i, letI := (𝕋).topology
      Representation.IsIrreducible (π₀ i).representation ∧ (π₀ i).IsAdmissible)
    (y : Equiv.Perm (Fin B₀.length)) (τ : Equiv.Perm (Fin (permutedShape B₀ y).length))
    (θ : (κ → ℂ) → Fin B₀.length → ℂ)
    (X : RationalFamily π₀ (permutedBlocks y π₀) θ (fun t => permutedParameter y (θ t)))
    (hX : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν y π₀) θ X)
    (Z : RationalFamily π₀
      (permutedBlocks ((show Equiv.Perm (Fin B₀.length) from τ) * y) π₀) θ
      (fun t => permutedParameter ((show Equiv.Perm (Fin B₀.length) from τ) * y) (θ t)))
    (hZ : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
      ((show Equiv.Perm (Fin B₀.length) from τ) * y) π₀) θ Z)
    (t₀ : κ → ℂ) (hXreg : X.IsRegularAt t₀) (hZreg : Z.IsRegularAt t₀)
    {C : BlockShape N} {S : BlockRefinement C} {δ : ∀ g, Blocks.{uF, max uF uV} 𝕋 (S g)}
    {v : ∀ g, Fin (S g).length → ℝ} {J : Blocks.{uF, max uF uV} 𝕋 C}
    (hδ : ∀ i j, letI := (𝕋).topology; IsAdmissible (δ i j).representation)
    (hPair : HasRefinedPairPolynomials.{uF, uV} F ψ ν C S J δ v)
    (ι : ∀ i, letI := (𝕋).topology
      (J i).representation.IntertwiningMap ((𝕋).twistedProductInduced (S i) (δ i) (v i)).representation)
    (hι : ∀ g, Function.Injective (ι g)) (σ : Equiv.Perm (Fin C.length))
    (Q : RationalFamily J (permutedBlocks σ J) id (permutedParameter σ))
    (hQ : IsNormalizedPresentation F ψ ν σ J Q)
    (μ : (κ → ℂ) → Fin C.length → ℂ) (c : Fin C.length → ℂ) (nμ : Fin C.length → κ → ℤ)
    (hμ : ∀ t, μ t = fun g => c g + ∑ i, (nμ g i : ℂ) * t i)
    (hQreg : Q.IsRegularAt (μ t₀)) (hQs : Function.Surjective (Q.value (μ t₀)))
    (P₀ : RationalFamily (Parabolic.flattenedSmoothFamily F 𝕋 C S δ)
      (permutedBlocks (refinedPermutation C S σ) (Parabolic.flattenedSmoothFamily F 𝕋 C S δ)) id
      (permutedParameter (refinedPermutation C S σ)))
    (hP₀ : IsNormalizedPresentation F ψ ν (refinedPermutation C S σ)
      (Parabolic.flattenedSmoothFamily F 𝕋 C S δ) P₀)
    (s₀ : κ → ℂ) (hP₀reg : P₀.IsRegularAt (refinedParameter C S v (μ s₀)))
    (hB : C.flatten S = permutedShape B₀ y)
    (hπ : HEq (Parabolic.flattenedSmoothFamily F 𝕋 C S δ) (permutedBlocks y π₀))
    (hθf : HEq (fun t => refinedParameter C S v (μ t)) (fun t => permutedParameter y (θ t)))
    (hρ : HEq (refinedPermutation C S σ) τ)
    (hrange : ∀ t f, ∃ g, X.num t f = inducedCast 𝕋 hB hπ (heq_apply_of_heq hB hθf t)
      (refinementSourceEquiv 𝕋 C S (refinedBlocks 𝕋 C S δ v) δ v (μ t) (fun _ => Iso.refl _)
        (inducedBlockMap (B := C) (π := J) (π' := refinedBlocks 𝕋 C S δ v) ι (μ t) g)))
    (hinv : ∀ g, ∃ f, X.value t₀ f = inducedCast 𝕋 hB hπ (heq_apply_of_heq hB hθf t₀)
      (refinementSourceEquiv 𝕋 C S (refinedBlocks 𝕋 C S δ v) δ v (μ t₀) (fun _ => Iso.refl _)
        (inducedBlockMap (B := C) (π := J) (π' := refinedBlocks 𝕋 C S δ v) ι (μ t₀) g))) :
    (∀ t f, ∃ g, Z.num t f = inducedCast 𝕋 (permutedShape_heq_of_heq hB hρ)
      (permutedBlocks_heq_of_heq hB hπ hρ)
      (permutedParameter_heq_of_heq hB (heq_apply_of_heq hB hθf t) hρ)
      (refinementTargetEquiv.{uF, max uF uV} 𝕋 C S σ (refinedBlocks 𝕋 C S δ v) δ v (μ t)
        (fun _ => Iso.refl _)
        (inducedBlockMap (B := permutedShape C σ) (π := permutedBlocks σ J)
          (π' := permutedBlocks σ (refinedBlocks 𝕋 C S δ v)) (fun i => ι (σ⁻¹ i))
          (permutedParameter σ (μ t)) g))) ∧
    (∀ g, ∃ f, Z.value t₀ f = inducedCast 𝕋 (permutedShape_heq_of_heq hB hρ)
      (permutedBlocks_heq_of_heq hB hπ hρ)
      (permutedParameter_heq_of_heq hB (heq_apply_of_heq hB hθf t₀) hρ)
      (refinementTargetEquiv.{uF, max uF uV} 𝕋 C S σ (refinedBlocks 𝕋 C S δ v) δ v (μ t₀)
        (fun _ => Iso.refl _)
        (inducedBlockMap (B := permutedShape C σ) (π := permutedBlocks σ J)
          (π' := permutedBlocks σ (refinedBlocks 𝕋 C S δ v)) (fun i => ι (σ⁻¹ i))
          (permutedParameter σ (μ t₀)) g))) := by
  have hθ' : HEq (fun t => id (refinedParameter C S v (μ t))) (fun t => permutedParameter y (θ t)) :=
    hθf
  obtain ⟨X', hXX'⟩ := RationalFamily.exists_heq_target (κ := κ) hB.symm hπ.symm hθ'.symm X
  have hY : IsRestrictedPresentation
      (IsNormalizedPresentation F ψ ν (refinedPermutation C S σ)
        (Parabolic.flattenedSmoothFamily F 𝕋 C S δ))
      (fun t => refinedParameter C S v (μ t))
      (P₀.affineRestrict (fun t => refinedParameter C S v (μ t)) _ _
        (refinedParameter_comp_affine C S v μ c nμ hμ) ⟨s₀, hP₀reg⟩) :=
    ⟨P₀, hP₀, P₀.isRestrictionOf_affineRestrict _ _ _ _ _⟩
  obtain ⟨Z', hZZ'⟩ := RationalFamily.exists_heq_target (κ := κ)
    (permutedShape_heq_of_heq hB hρ).symm (permutedBlocks_heq_of_heq hB hπ hρ).symm
    (permutedParameterFun_heq_of_heq hB hθf hρ).symm Z
  obtain ⟨a, b, ha, hb, hmove⟩ := swap_hmove_generic.{uF, uV} ψ ν hδ hPair ι σ Q hQ P₀ hP₀ μ c nμ
    hμ s₀ hP₀reg t₀ hQreg
  have hcoc := fun t => swap_hcoc_generic.{uF, uV} ψ ν hC π₀ hπ₀ y τ θ X hX Z hZ
    (refinedPermutation C S σ) (Parabolic.flattenedSmoothFamily F 𝕋 C S δ)
    (fun t => id (refinedParameter C S v (μ t)))
    (P₀.affineRestrict (fun t => refinedParameter C S v (μ t)) _ _
      (refinedParameter_comp_affine C S v μ c nμ hμ) ⟨s₀, hP₀reg⟩) hY hB hπ hθ' hρ X' hXX' Z' hZZ' t
  have hXnum (t : κ → ℂ) (f) := RationalFamily.heq_num (κ := κ) rfl hB.symm HEq.rfl hπ.symm HEq.rfl
    hθ'.symm hXX' t (x₁ := f) (x₂ := f) HEq.rfl
  have hZnum (t : κ → ℂ) (f) := RationalFamily.heq_num (κ := κ) rfl
    (permutedShape_heq_of_heq hB hρ).symm HEq.rfl (permutedBlocks_heq_of_heq hB hπ hρ).symm HEq.rfl
    (permutedParameterFun_heq_of_heq hB hθf hρ).symm hZZ' t (x₁ := f) (x₂ := f) HEq.rfl
  have hMden : (Q.affineRestrict μ c nμ hμ ⟨t₀, hQreg⟩).denAt t₀ = Q.denAt (μ t₀) := by
    rw [RationalFamily.denAt_affineRestrict]
  have hMval : (Q.affineRestrict μ c nμ hμ ⟨t₀, hQreg⟩).value t₀ = Q.value (μ t₀) := by
    unfold RationalFamily.value
    rw [hMden]
    rfl
  have hmain := embeddedImage_transfer.{uF, max uF uV} X'
    (P₀.affineRestrict (fun t => refinedParameter C S v (μ t)) _ _
      (refinedParameter_comp_affine C S v μ c nμ hμ) ⟨s₀, hP₀reg⟩) Z'
    (Q.affineRestrict μ c nμ hμ ⟨t₀, hQreg⟩)
    (fun t => letI := (𝕋).topology
      (refinementSourceEquiv 𝕋 C S (refinedBlocks 𝕋 C S δ v) δ v (μ t)
        (fun _ => Iso.refl _)).toIntertwiningMap.comp
        (inducedBlockMap (B := C) (π := J) (π' := refinedBlocks 𝕋 C S δ v) ι (μ t)))
    (srcEmbChart.{uF, uV} 𝕋 C S δ v ι)
    (fun t f => compactRestriction_srcEmb.{uF, uV} 𝕋 C S δ v ι (μ t) f)
    (fun t => srcEmb_injective.{uF, uV} 𝕋 C S δ v ι hι (μ t))
    (fun t => letI := (𝕋).topology
      (refinementTargetEquiv.{uF, max uF uV} 𝕋 C S σ (refinedBlocks 𝕋 C S δ v) δ v (μ t)
        (fun _ => Iso.refl _)).toIntertwiningMap.comp
        (inducedBlockMap (B := permutedShape C σ) (π := permutedBlocks σ J)
          (π' := permutedBlocks σ (refinedBlocks 𝕋 C S δ v)) (fun i => ι (σ⁻¹ i))
          (permutedParameter σ (μ t))))
    (tgtEmbChart.{uF, uV} 𝕋 C S δ v ι σ)
    (fun t f => compactRestriction_tgtEmb.{uF, uV} 𝕋 C S δ v ι σ (μ t) f) a b hcoc hmove
    (fun t f => by
      obtain ⟨g, hg⟩ := hrange t f
      exact ⟨g, eq_of_heq (((hXnum t f).2.symm.trans (heq_of_eq hg)).trans
        (inducedCast_heq.{uF, max uF uV} 𝕋 _ _ _ _))⟩)
    (by
      change X'.denAt t₀ ≠ 0
      rw [← (hXnum t₀ 0).1]
      exact hXreg)
    (by
      change Z'.denAt t₀ ≠ 0
      rw [← (hZnum t₀ 0).1]
      exact hZreg)
    (by
      change (Q.affineRestrict μ c nμ hμ ⟨t₀, hQreg⟩).denAt t₀ ≠ 0
      rw [hMden]
      exact hQreg)
    (ha t₀) (hb t₀) (by rw [hMval]; exact hQs)
    (fun g => by
      obtain ⟨f, hf⟩ := hinv g
      refine ⟨f, eq_of_heq ?_⟩
      have hv := RationalFamily.heq_value (κ := κ) rfl hB.symm HEq.rfl hπ.symm HEq.rfl hθ'.symm hXX'
        t₀ (x₁ := f) (x₂ := f) HEq.rfl
      exact (hv.symm.trans (heq_of_eq hf)).trans (inducedCast_heq.{uF, max uF uV} 𝕋 _ _ _ _))
  obtain ⟨h1, h2⟩ := hmain
  refine ⟨fun t f => ?_, fun g => ?_⟩
  · obtain ⟨g, hg⟩ := h1 t f
    exact ⟨g, eq_of_heq (((hZnum t f).2.trans (heq_of_eq hg)).trans
      (inducedCast_heq.{uF, max uF uV} 𝕋 _ _ _ _).symm)⟩
  · obtain ⟨f, hf⟩ := h2 g
    refine ⟨f, eq_of_heq ?_⟩
    have hv := RationalFamily.heq_value (κ := κ) rfl (permutedShape_heq_of_heq hB hρ).symm HEq.rfl
      (permutedBlocks_heq_of_heq hB hπ hρ).symm HEq.rfl
      (permutedParameterFun_heq_of_heq hB hθf hρ).symm hZZ' t₀ (x₁ := f) (x₂ := f) HEq.rfl
    exact (hv.trans (heq_of_eq hf)).trans (inducedCast_heq.{uF, max uF uV} 𝕋 _ _ _ _).symm

end GenericMove

end Langlands.NormalizedIntertwining
