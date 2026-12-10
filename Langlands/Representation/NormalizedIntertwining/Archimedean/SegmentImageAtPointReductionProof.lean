import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentImageAtPointReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedSegmentImageProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRefinementAlignment
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedRangeSquare
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedRestrictionValue
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentImageAtPointLengthAdditive

/-! # Proof of the reduction for the archimedean segment image inclusion -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Geometric Langlands.Archimedean SegmentRefinement

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 15000

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

section RefinedData

variable {m : ℕ} {n : Fin m → ℕ} (k : Fin m → ℕ) {C : ∀ i, BlockShape (n i + 1)}
  (v : ∀ i, Fin (C i).length → ℝ) (s : Fin m → ℂ)

local notation "P" => Equiv.Perm (Fin (∑ i, (k i + 1)))

private theorem refined_copyParameter_eq (p : P) :
    let Bp := permutedShape (segmentShape n k) p
    let Cp := refinement k C p
    let e := Bp.flattenBlockEquiv Cp
    let u := permutedParameter (B := segmentShape n k) p (segmentParameter k s)
    let vp (i : Fin Bp.length) (j : Fin (Cp i).length) := v ((segmentPosition k).symm (p⁻¹ i)).1 j
    (fun j => u (e.symm j).1 + (vp (e.symm j).1 (e.symm j).2 : ℂ)) = copyParameter k v s p := by
  intro Bp Cp e u vp
  funext j
  obtain ⟨⟨j, l⟩, rfl⟩ := e.surjective j
  rw [e.symm_apply_apply]
  exact (copyParameter_flatten k v s p j l).symm

set_option maxHeartbeats 3200000 in
/-- Transport a coarse segment square to equal refined data written in copy order. -/
private theorem segment_refinement_range_square
    (hR : RefinedIntertwiningAtPointFor F S) (a : Fˣ) (π : ∀ i, Block F (n i + 1))
    (δ : ∀ i, Blocks F (C i)) (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hδ : ∀ i l, (δ i l).IsIrreducibleAdmissible)
    (hprod : ∀ i, IsProductPresentation (π i) (C i) (δ i) (v i))
    (p σ : P) {E : BlockShape (∑ i, (k i + 1) * (n i + 1))} {D : Blocks F E}
    {t : Fin E.length → ℂ} {τ : Equiv.Perm (Fin E.length)} :
    HEq (flatShape k C p) E → HEq (copyBlocks k δ p) D → HEq (copyParameter k v s p) t →
    HEq (refinedPermutation (permutedShape (segmentShape n k) p) (refinement k C p) σ) τ →
    IsNormalizedHolomorphicAt S a (B := E) τ D t →
    RefinementRangeSquare S a
      (permutedBlocks (B := segmentShape n k) p (segmentBlocks k π)) D
      (permutedParameter (B := segmentShape n k) p (segmentParameter k s)) t σ τ := by
  intro hE hD ht hτ hI
  let Bp := permutedShape (segmentShape n k) p
  let Cp := refinement k C p
  let πp := permutedBlocks (B := segmentShape n k) p (segmentBlocks k π)
  let sp := permutedParameter (B := segmentShape n k) p (segmentParameter k s)
  let j (i : Fin Bp.length) := ((segmentPosition k).symm (p⁻¹ i)).1
  let δp (i : Fin Bp.length) : Blocks F (Cp i) := δ (j i)
  let vp (i : Fin Bp.length) : Fin (Cp i).length → ℝ := v (j i)
  let e := Bp.flattenBlockEquiv Cp
  have hD₀ : (fun l => δp (e.symm l).1 (e.symm l).2) = copyBlocks k δ p := rfl
  exact refinedRangeSquare_of_data_eq (E := E) (D := D) (t := t) (τ := τ) hR a πp Cp δp vp
    (fun i => hπ (j i)) (fun i l => hδ (j i) l) (fun i => hprod (j i)) σ sp
    hE ((heq_of_eq hD₀).trans hD)
    ((heq_of_eq (refined_copyParameter_eq k v s p)).trans ht) hτ hI

private theorem lifted_segment_permutations (w' : P) :
    let B₀ := segmentShape n k
    let w := segmentReversal k
    let p := w'⁻¹
    let q := w' * p
    let lift (u : P) := refinedPermutation (permutedShape B₀ p) (refinement k C p) u
    let ξ := toCopies k C p
    let ν := toGrouped k C p
    let R := groupedReversal k C p
    let W := (ξ * ν⁻¹) * R * (ν * ξ⁻¹)
    lift w' = ξ ∧ lift (w * w') = W * ξ ∧
      HEq (refinedPermutation (permutedShape B₀ q) (refinement k C q) w) W := by
  intro B₀ w p q lift ξ ν R W
  have hξ : lift w' = ξ := refinedPermutation_toCopies k C p w' (by simp [p])
  have hprod : (w * w') * p = w := by simp [p, mul_assoc]
  have hWξ : lift (w * w') = W * ξ := by
    change refinedPermutation (permutedShape B₀ p) (refinement k C p) (w * w') = _
    rw [refinedPermutation_grouped k C p (w * w') hprod]
    simp [W, ξ, ν, R, mul_assoc]
  have hw := refinedPermutation_mul_heq k (C := C) p w' w
  change HEq (refinedPermutation (permutedShape B₀ q) (refinement k C q) w)
    (lift (w * w') * (lift w')⁻¹) at hw
  rw [hWξ, hξ] at hw
  exact ⟨hξ, hWξ, by simpa only [mul_assoc, mul_inv_cancel, mul_one] using hw⟩

end RefinedData

private theorem refinementRangeSquare_permuted {N : ℕ} {B E : BlockShape N}
    {π : Blocks F B} {D : Blocks F E} {a : Fˣ} (s : Fin B.length → ℂ) (t : Fin E.length → ℂ)
    (p σ τ : Equiv.Perm (Fin B.length)) (W : Equiv.Perm (Fin E.length))
    (h : IsNormalizedHolomorphicAt S a (B := E) W D t →
      RefinementRangeSquare S a (permutedBlocks (σ * p) π) D
        (permutedParameter (B := B) (σ * p) s) t τ W) :
    IsNormalizedHolomorphicAt S a (B := E) W D t →
      RefinementRangeSquare S a (permutedBlocks (B := permutedShape B p) σ (permutedBlocks p π)) D
        (permutedParameter (B := permutedShape B p) σ (permutedParameter (B := B) p s)) t τ W :=
  h

set_option maxHeartbeats 4200000 in
/-- Length-additive composition and the three refinement squares transfer the refined
comparison to the values of the restricted coarse arrows. -/
private theorem restricted_image_le_of_refined {N : ℕ} {B E : BlockShape N}
    {π : Blocks F B} {D : Blocks F E} {a : Fˣ} (hC : LengthAdditiveNormalizedCocycleFor F S)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (σ τ : Equiv.Perm (Fin B.length))
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    (ξ W : Equiv.Perm (Fin E.length)) {κ : Type} [Fintype κ]
    (θ : (κ → ℂ) → Fin B.length → ℂ) (hθ : Differentiable ℂ θ) (x : κ → ℂ)
    (t : Fin E.length → ℂ) (hreg : RegularRangeComparison S a D t ξ W) :
    let B₂ := permutedShape B σ
    let π₂ := permutedBlocks σ π
    let θ₂ := fun y => permutedParameter (B := B) σ (θ y)
    let D₂ := permutedBlocks ξ D
    let t₂ := permutedParameter (B := E) ξ t
    (IsNormalizedHolomorphicAt S a (B := E) ξ D t → RefinementRangeSquare S a π D (θ x) t σ ξ) →
    (IsNormalizedHolomorphicAt S a (B := permutedShape E ξ) W D₂ t₂ →
      RefinementRangeSquare S a π₂ D₂ (θ₂ x) t₂ τ W) →
    (IsNormalizedHolomorphicAt S a (B := E) (W * ξ) D t →
      RefinementRangeSquare S a π D (θ x) t (τ * σ) (W * ξ)) →
    ∀ A₂ A₃, IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation S a (B := B₂) τ π₂) θ₂) x A₂ →
      IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation S a (τ * σ) π) θ) x A₃ →
      ∀ g, ∃ f, (A₂.1 g : Langlands.GeneralLinear N F → ℂ) = A₃.1 f := by
  intro B₂ π₂ θ₂ D₂ t₂ square₁ square₂ square₃ A₂ A₃ h₂ h₃ g
  obtain ⟨hI₁, hI₂, hI₃, A₂', A₃', h₂', h₃', hFlat⟩ := hreg
  have hs₁ := square₁ hI₁
  have hs₂ := square₂ hI₂
  have hs₃ := square₃ hI₃
  have hπ₂ (i : Fin B₂.length) : (π₂ i).IsIrreducibleAdmissible := hπ (σ⁻¹ i)
  have hθ₂ : Differentiable ℂ θ₂ :=
    differentiable_pi.2 fun _ => (differentiable_pi.1 hθ) _
  have hidentity (u : Equiv.Perm (Fin B.length)) :
      permutationInversionCount B.length (1 * u) =
        permutationInversionCount B.length 1 + permutationInversionCount B.length u := by
    rw [one_mul, permutationInversionCount_one, zero_add]
  have hN₂ : IsNormalizedValue S a (B := B₂) τ π₂ (θ₂ x) A₂ :=
    isNormalizedValue_of_restricted_of_identity_cocycle (B := B₂) (π := π₂) (a := a) (σ := τ)
      (hC a N B₂ π₂ hπ₂ τ 1 (hidentity τ))
      hθ₂ x h₂ hs₂.1
  have hN₃ : IsNormalizedValue S a (B := B) (τ * σ) π (θ x) A₃ :=
    isNormalizedValue_of_restricted_of_identity_cocycle (B := B) (π := π) (a := a) (σ := τ * σ)
      (hC a N B π hπ (τ * σ) 1 (hidentity (τ * σ)))
      hθ x h₃ hs₃.1
  obtain ⟨P₁, hP₁, hr₁⟩ := hs₁.1
  have hcomp := normalizedValue_compAt (B := B) (π := π) (a := a)
    (hC a N B π hπ σ τ hlen) (θ x)
    (A := P₁.value (θ x)) (D := A₂) (E := A₃) ⟨P₁, hP₁, hr₁, rfl⟩ hN₂ hN₃
  have hcoarse : LinearMap.range A₃.1 ≤ LinearMap.range A₂.1 := by
    rw [hcomp]
    exact LinearMap.range_comp_le_range _ _
  obtain ⟨T₂, b₂, hrange₂⟩ := hs₂.2 A₂ A₂' hN₂ h₂'
  obtain ⟨T₃, b₃, hrange₃⟩ := hs₃.2 A₃ A₃' hN₃ h₃'
  have hadm (i : Fin B₂.length) : IsAdmissibleGKModule ((permutedBlocks (B := B₂) τ π₂) i).gkRep :=
    (hπ₂ (τ⁻¹ i)).2
  exact exists_apply_eq_of_refined_range_le (B := permutedShape B₂ τ) (B' := permutedShape (permutedShape E ξ) W)
    (π := permutedBlocks (B := B₂) τ π₂) (π' := permutedBlocks (B := permutedShape E ξ) W D₂)
    (s := permutedParameter (B := B₂) τ (θ₂ x)) (s' := permutedParameter (B := permutedShape E ξ) W t₂)
    (π₂ := π₂) (π₃ := π) (s₂ := θ₂ x) (s₃ := θ x)
    hadm A₂ A₃ T₂ T₃ b₂.1 b₃ hcoarse hrange₂ hrange₃ hFlat g

set_option maxHeartbeats 4200000 in
/-- The coarse composition is length-additive and the refined compositions are
on discrete series blocks. These two forms of the cocycle suffice for MW §I.11 (ii). -/
theorem segmentImageAtPointFor_of_cocycle_inputs (hS : ∀ x, S.IsDiscrete x → S.exponentRe x = 0)
    (hC : LengthAdditiveNormalizedCocycleFor F S) (hDC : DiscreteSeriesNormalizedCocycleFor F S)
    (hT : TemperedHolomorphyOnClosedCone S)
    (hDh : DiscreteSeriesHolomorphyFor F S) (hD : DiscreteSeriesSegmentDiagramAtPointFor F S)
    (hE : SegmentQuotientExistenceFor F S) (hR : RefinedIntertwiningAtPointFor F S) :
    SegmentImageAtPointFor F S := by
  intro a m n k π hπ ε hε hprod w' s
  dsimp only
  intro ha hc
  classical
  choose C δ v hδ hv hpres using hprod
  let P := Equiv.Perm (Fin (∑ i, (k i + 1)))
  let p : P := w'⁻¹
  let q : P := w' * p
  let w : P := segmentReversal k
  let B₀ := segmentShape n k
  let π₀ := segmentBlocks k π
  let π' := permutedBlocks (B := B₀) p π₀
  let lam' := fun u => permutedParameter (B := B₀) p (segmentParameter k u)
  have hπ₀ (i : Fin m) : (π i).IsIrreducibleAdmissible := (hπ i).1
  have hδ₀ (i : Fin m) (l : Fin (C i).length) : (δ i l).IsIrreducibleAdmissible := (hδ i l).1
  let E := flatShape k C p
  let D := copyBlocks k δ p
  let t := copyParameter k v s p
  let ξ := toCopies k C p
  let ν := toGrouped k C p
  let R := groupedReversal k C p
  let W := (ξ * ν⁻¹) * R * (ν * ξ⁻¹)
  let E₂ := permutedShape E ξ
  let D₂ := permutedBlocks ξ D
  let t₂ := permutedParameter (B := E) ξ t
  have hap : ∀ i j : Fin E.length, i < j → -1 < (t i - t j).re :=
    copyParameter_gap k v s p ε hv ha
  have hreg : RegularRangeComparison S a D t ξ W :=
    refinedImageAtPoint_of_discreteSeriesCocycle k δ v s hS hDC hT hDh hD hE a hδ p ε hv hc hap
  have hlen := segmentReversal_mul_length_of_parameter_gap k s w' hε (by
    intro i j hij
    have hg := ha i j hij
    change -ε < (segmentParameter k s ((w'⁻¹)⁻¹ i) - segmentParameter k s ((w'⁻¹)⁻¹ j)).re at hg
    simpa only [inv_inv] using hg)
  obtain ⟨hξ, hWξ, hW⟩ := lifted_segment_permutations k (C := C) w'
  have halign := permuted_copyData_heq k δ v s p w' ξ hξ
  have hs₁ := segment_refinement_range_square k v s hR a π δ hπ₀ hδ₀ hpres p w'
    (E := E) (D := D) (t := t) (τ := ξ) HEq.rfl HEq.rfl HEq.rfl (heq_of_eq hξ)
  have hs₂ := segment_refinement_range_square k v s hR a π δ hπ₀ hδ₀ hpres q w
    (E := E₂) (D := D₂) (t := t₂) (τ := W)
    halign.1.symm halign.2.1.symm halign.2.2.symm hW
  have hs₃ := segment_refinement_range_square k v s hR a π δ hπ₀ hδ₀ hpres p (w * w')
    (E := E) (D := D) (t := t) (τ := W * ξ) HEq.rfl HEq.rfl HEq.rfl (heq_of_eq hWξ)
  have hlam' : Differentiable ℂ lam' := by
    refine differentiable_pi.2 fun j => ?_
    simp only [lam', permutedParameter, segmentParameter]
    fun_prop
  exact restricted_image_le_of_refined (B := permutedShape B₀ p) (E := E) (π := π') (D := D) (a := a)
    hC (fun i => hπ₀ ((segmentPosition k).symm (p⁻¹ i)).1) w' w hlen ξ W lam' hlam' s t hreg hs₁
    (refinementRangeSquare_permuted (B := B₀) (π := π₀) (D := D₂)
      (segmentParameter k s) t₂ p w' w W hs₂) hs₃

/-- The refinement argument for MW §I.11 (ii) from the full normalized cocycle. -/
theorem segmentImageAtPointFor_of_inputs (hS : ∀ x, S.IsDiscrete x → S.exponentRe x = 0)
    (hC : NormalizedCocycleFor F S) (hT : TemperedHolomorphyOnClosedCone S)
    (hDh : DiscreteSeriesHolomorphyFor F S) (hD : DiscreteSeriesSegmentDiagramAtPointFor F S)
    (hE : SegmentQuotientExistenceFor F S) (hR : RefinedIntertwiningAtPointFor F S) :
    SegmentImageAtPointFor F S :=
  segmentImageAtPointFor_of_cocycle_inputs hS (fun a N B π hπ σ τ _ => hC a N B π hπ σ τ)
    (fun a N B π hπ => hC a N B π (fun i => (hπ i).1)) hT hDh hD hE hR

/-- The archimedean point image inclusion follows from the six inputs of the
refinement argument. -/
theorem segmentImageAtPointReduction : SegmentImageAtPointReductionStatement := by
  intro hC hT hDh hD hE hR
  exact ⟨segmentImageAtPointFor_of_inputs (fun _ hx => hx.1) hC.1 hT.1 hDh.1 hD.1 hE.1 hR.1,
    segmentImageAtPointFor_of_inputs (fun _ hx => hx) hC.2 hT.2 hDh.2 hD.2 hE.2 hR.2⟩

end Langlands.NormalizedIntertwining.Archimedean
