import Langlands.Endoscopy.TwistedGL.RightRectangleSquares

/-! # Descent of the block equivalences and the right rectangle for twisted GL -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric NormalizedIntertwining HarmonicAnalysis

universe u v uF uV

section RowQuotient

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S g))
  (σ : ∀ g, Equiv.Perm (Fin (S g).length)) (v : ∀ g, Fin (S g).length → ℝ)
  (Q : RowFamilies F B S δ σ) (t : Fin B.length → ℂ)

/-- The row quotient on the refined model of a section of the coarse induction. -/
theorem rowQuotient_refinementSourceEquiv
    (x : induced F.canonicalTopologicalData B (refinedBlocks F.canonicalTopologicalData B S δ v) t) :
    rowQuotient.{uF, uV} F B S δ σ v Q t
        (refinementSourceEquiv F.canonicalTopologicalData B S
          (refinedBlocks F.canonicalTopologicalData B S δ v) δ v t (fun _ => Iso.refl _) x) =
      localImageQuotMap.{uF, uV} F.canonicalTopologicalData B S δ σ v Q t x := by
  let := F.canonicalTopologicalData.topology
  exact congrArg (localImageQuotMap.{uF, uV} F.canonicalTopologicalData B S δ σ v Q t)
    ((refinementSourceEquiv F.canonicalTopologicalData B S
      (refinedBlocks F.canonicalTopologicalData B S δ v) δ v t
        (fun _ => Iso.refl _)).symm_apply_apply x)

end RowQuotient

section Descent

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
  (δ' δ : ∀ g, Blocks.{u, max u v} F.canonicalTopologicalData (S g))
  (v₀ : ∀ g, Fin (S g).length → ℝ)
  (Q' : RowFamilies F B S δ' (rowReversals B S))
  (Q : RowFamilies F B S δ (rowReversals B S))
  (e : ∀ g, BlockEquivalences F.canonicalTopologicalData (S g) (δ' g) (δ g))

local notation "𝕋" => F.canonicalTopologicalData

/-- A descended family intertwines the row quotients with the block equivalences of the
products induced from the real exponents. -/
theorem localImageQuot_productEquiv
    (b : BlockEquivalences 𝕋 B (localImage.{u, max u v} 𝕋 B S δ' (rowReversals B S) v₀ Q')
      (localImage.{u, max u v} 𝕋 B S δ (rowReversals B S) v₀ Q))
    (hb : DescendsOnRows.{u, v} F B S δ' δ v₀ Q' Q e b) (g : Fin B.length) :
    letI := F.canonicalTopologicalData.topology
    (localImageQuot 𝕋 B S δ (rowReversals B S) v₀ Q g).comp
        (productEquiv 𝕋 (v₀ g) (e g)).toIntertwiningMap =
      (b g).toIntertwiningMap.comp (localImageQuot 𝕋 B S δ' (rowReversals B S) v₀ Q' g) := by
  let := F.canonicalTopologicalData.topology
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro y
  have hy : (yEquiv 𝕋 (S g) (δ' g) (v₀ g)).symm.toLinearEquiv
      (yEquiv 𝕋 (S g) (δ' g) (v₀ g) y) = y :=
    (yEquiv 𝕋 (S g) (δ' g) (v₀ g)).symm_apply_apply y
  have h₂ : (yEquiv 𝕋 (S g) (δ g) (v₀ g)).symm.toLinearEquiv
      (induceBlocks 𝕋 (S g) (δ' g) (δ g) (e g) (fun i => (v₀ g i : ℂ))
        (yEquiv 𝕋 (S g) (δ' g) (v₀ g) y)) = productEquiv 𝕋 (v₀ g) (e g) y := by
    rw [productEquiv_apply]
    rfl
  have h : (b g).toLinearEquiv (blockImageQuot 𝕋 (S g) (δ' g) Fin.revPerm (v₀ g) (Q' g)
        ((yEquiv 𝕋 (S g) (δ' g) (v₀ g)).symm.toLinearEquiv (yEquiv 𝕋 (S g) (δ' g) (v₀ g) y))) =
      blockImageQuot 𝕋 (S g) (δ g) Fin.revPerm (v₀ g) (Q g)
        ((yEquiv 𝕋 (S g) (δ g) (v₀ g)).symm.toLinearEquiv
          (induceBlocks 𝕋 (S g) (δ' g) (δ g) (e g) (fun i => (v₀ g i : ℂ))
            (yEquiv 𝕋 (S g) (δ' g) (v₀ g) y))) :=
    hb g (yEquiv 𝕋 (S g) (δ' g) (v₀ g) y)
  rw [hy, h₂] at h
  exact h.symm

set_option maxHeartbeats 4000000 in
/-- The first-order row equivalences on the refined model are the refinement of the products
of the row equivalences. -/
theorem firstEquivalences_refinementSourceEquiv
    (x : induced 𝕋 B (refinedBlocks 𝕋 B S δ' v₀) 0) :
    letI := F.canonicalTopologicalData.topology
    induceBlocks 𝕋 (B.flatten S) (Parabolic.flattenedSmoothFamily F 𝕋 B S δ')
        (Parabolic.flattenedSmoothFamily F 𝕋 B S δ) (firstEquivalences.{u, v} F B S δ' δ e)
        (flatParameter B S (shiftedInner B S v₀ 0))
        (refinementSourceEquiv 𝕋 B S (refinedBlocks 𝕋 B S δ' v₀) δ' v₀ 0
          (fun _ => Iso.refl _) x) =
      refinementSourceEquiv 𝕋 B S (refinedBlocks 𝕋 B S δ v₀) δ v₀ 0 (fun _ => Iso.refl _)
        (inducedBlockMap (fun g => (productEquiv 𝕋 (v₀ g) (e g)).toIntertwiningMap) 0 x) :=
  (refinementSourceEquiv_naturality 𝕋 B S v₀ e 0 x).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The induced row quotients intertwine the induced products of the row equivalences with
the induced descended equivalences. -/
theorem localImageQuotMap_productEquiv
    (b : BlockEquivalences 𝕋 B (localImage.{u, max u v} 𝕋 B S δ' (rowReversals B S) v₀ Q')
      (localImage.{u, max u v} 𝕋 B S δ (rowReversals B S) v₀ Q))
    (hb : DescendsOnRows.{u, v} F B S δ' δ v₀ Q' Q e b)
    (x : induced 𝕋 B (refinedBlocks 𝕋 B S δ' v₀) 0) :
    letI := F.canonicalTopologicalData.topology
    localImageQuotMap.{u, v} 𝕋 B S δ (rowReversals B S) v₀ Q 0
        (inducedBlockMap (fun g => (productEquiv 𝕋 (v₀ g) (e g)).toIntertwiningMap) 0 x) =
      induceBlocks 𝕋 B (localImage.{u, max u v} 𝕋 B S δ' (rowReversals B S) v₀ Q')
        (localImage.{u, max u v} 𝕋 B S δ (rowReversals B S) v₀ Q) b 0
        (localImageQuotMap.{u, v} 𝕋 B S δ' (rowReversals B S) v₀ Q' 0 x) := by
  let := F.canonicalTopologicalData.topology
  refine (inducedBlockMap_comp 𝕋 (fun g => (productEquiv 𝕋 (v₀ g) (e g)).toIntertwiningMap)
    (fun g => localImageQuot 𝕋 B S δ (rowReversals B S) v₀ Q g) 0 x).symm.trans ?_
  refine Eq.trans ?_ (inducedBlockMap_comp 𝕋
    (fun g => localImageQuot 𝕋 B S δ' (rowReversals B S) v₀ Q' g)
    (fun g => (b g).toIntertwiningMap) 0 x)
  exact congrArg (fun a => inducedBlockMap a 0 x)
    (funext fun g => localImageQuot_productEquiv F B S δ' δ v₀ Q' Q e b hb g)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The lower square on the refined model of the flattened induction. -/
theorem rowQuotient_naturality_refined
    (b : BlockEquivalences 𝕋 B (localImage.{u, max u v} 𝕋 B S δ' (rowReversals B S) v₀ Q')
      (localImage.{u, max u v} 𝕋 B S δ (rowReversals B S) v₀ Q))
    (hb : DescendsOnRows.{u, v} F B S δ' δ v₀ Q' Q e b)
    (x : induced 𝕋 B (refinedBlocks 𝕋 B S δ' v₀) 0) :
    letI := F.canonicalTopologicalData.topology
    rowQuotient.{u, v} F B S δ (rowReversals B S) v₀ Q 0
        (induceBlocks 𝕋 (B.flatten S) (Parabolic.flattenedSmoothFamily F 𝕋 B S δ')
          (Parabolic.flattenedSmoothFamily F 𝕋 B S δ) (firstEquivalences.{u, v} F B S δ' δ e)
          (flatParameter B S (shiftedInner B S v₀ 0))
          (refinementSourceEquiv 𝕋 B S (refinedBlocks 𝕋 B S δ' v₀) δ' v₀ 0
            (fun _ => Iso.refl _) x)) =
      induceBlocks 𝕋 B (localImage.{u, max u v} 𝕋 B S δ' (rowReversals B S) v₀ Q')
        (localImage.{u, max u v} 𝕋 B S δ (rowReversals B S) v₀ Q) b 0
        (rowQuotient.{u, v} F B S δ' (rowReversals B S) v₀ Q' 0
          (refinementSourceEquiv 𝕋 B S (refinedBlocks 𝕋 B S δ' v₀) δ' v₀ 0
            (fun _ => Iso.refl _) x)) := by
  let := F.canonicalTopologicalData.topology
  rw [firstEquivalences_refinementSourceEquiv.{u, v} F B S δ' δ v₀ e x,
    rowQuotient_refinementSourceEquiv.{u, v} F B S δ (rowReversals B S) v₀ Q 0,
    rowQuotient_refinementSourceEquiv.{u, v} F B S δ' (rowReversals B S) v₀ Q' 0 x]
  exact localImageQuotMap_productEquiv.{u, v} F B S δ' δ v₀ Q' Q e b hb x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The lower square: the row quotients intertwine the induced row equivalences with the
induced descended equivalences. -/
theorem rowQuotient_naturality
    (b : BlockEquivalences 𝕋 B (localImage.{u, max u v} 𝕋 B S δ' (rowReversals B S) v₀ Q')
      (localImage.{u, max u v} 𝕋 B S δ (rowReversals B S) v₀ Q))
    (hb : DescendsOnRows.{u, v} F B S δ' δ v₀ Q' Q e b)
    (f : induced 𝕋 (B.flatten S) (Parabolic.flattenedSmoothFamily F 𝕋 B S δ')
      (flatParameter B S (shiftedInner B S v₀ 0))) :
    letI := F.canonicalTopologicalData.topology
    rowQuotient.{u, v} F B S δ (rowReversals B S) v₀ Q 0
        (induceBlocks 𝕋 (B.flatten S) (Parabolic.flattenedSmoothFamily F 𝕋 B S δ')
          (Parabolic.flattenedSmoothFamily F 𝕋 B S δ) (firstEquivalences.{u, v} F B S δ' δ e)
          (flatParameter B S (shiftedInner B S v₀ 0)) f) =
      induceBlocks 𝕋 B (localImage.{u, max u v} 𝕋 B S δ' (rowReversals B S) v₀ Q')
        (localImage.{u, max u v} 𝕋 B S δ (rowReversals B S) v₀ Q) b 0
        (rowQuotient.{u, v} F B S δ' (rowReversals B S) v₀ Q' 0 f) := by
  let := F.canonicalTopologicalData.topology
  obtain ⟨x, rfl⟩ := EquivLike.surjective
    (refinementSourceEquiv 𝕋 B S (refinedBlocks 𝕋 B S δ' v₀) δ' v₀ 0 (fun _ => Iso.refl _)) f
  exact rowQuotient_naturality_refined F B S δ' δ v₀ Q' Q e b hb x

end Descent

set_option maxHeartbeats 1000000 in
/-- The right rectangle follows from its two squares. -/
theorem rightRectangle_of {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {n : ℕ} (B D : BlockShape n) (κ' κ : Blocks.{u, max u v} F.canonicalTopologicalData B)
    (π' π : Blocks.{u, max u v} F.canonicalTopologicalData D) (s : Fin D.length → ℂ)
    (r : Equiv.Perm (Fin D.length))
    (A' : ReorderingMap.{u, v} F D π' s r) (A : ReorderingMap.{u, v} F D π s r)
    (q' : InducedMap F.canonicalTopologicalData D π' s κ' 0)
    (q : InducedMap F.canonicalTopologicalData D π s κ 0)
    (e : BlockEquivalences F.canonicalTopologicalData D π' π)
    (b : BlockEquivalences F.canonicalTopologicalData B κ' κ)
    (h₁ : ∀ f, A (induceBlocks F.canonicalTopologicalData (permutedShape D r⁻¹)
        (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π)
        (reorderedEquivalences F.canonicalTopologicalData D π' π e r)
        (permutedParameter (B := D) r⁻¹ s) f) =
      induceBlocks F.canonicalTopologicalData D π' π e s (A' f))
    (h₂ : ∀ f, q (induceBlocks F.canonicalTopologicalData D π' π e s f) =
      induceBlocks F.canonicalTopologicalData B κ' κ b 0 (q' f)) :
    RightRectangle.{u, v} F B D κ' κ π' π s r A' A q' q e b := by
  unfold RightRectangle
  intros
  refine ⟨?_, ?_, ?_, h₁, h₂, fun f => (congrArg q (h₁ f)).trans (h₂ (A' f))⟩
  · exact inducedBlockMap_bijective F.canonicalTopologicalData
      (reorderedEquivalences F.canonicalTopologicalData D π' π e r) _
  · exact inducedBlockMap_bijective F.canonicalTopologicalData e s
  · exact inducedBlockMap_bijective F.canonicalTopologicalData b 0

section Assembly

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
  (δ' δ : ∀ g, Blocks.{u, max u v} F.canonicalTopologicalData (S g))
  (v₀ : ∀ g, Fin (S g).length → ℝ)
  (Q' : RowFamilies F B S δ' (rowReversals B S))
  (Q : RowFamilies F B S δ (rowReversals B S))
  (e : ∀ g, BlockEquivalences F.canonicalTopologicalData (S g) (δ' g) (δ g))

set_option maxHeartbeats 1000000 in
/-- On every row, the normalized values at the real exponents are natural in the block
equivalences. -/
theorem rowValue_naturality
    (hQ' : RegularRows F B S δ' (rowReversals B S) v₀ ψ ν Q')
    (hQ : RegularRows F B S δ (rowReversals B S) v₀ ψ ν Q) (g : Fin B.length)
    (f : induced F.canonicalTopologicalData (S g) (δ' g) (fun j => (v₀ g j : ℂ))) :
    letI := F.canonicalTopologicalData.topology
    (Q g).value (fun j => (v₀ g j : ℂ))
        (inducedBlockMap (fun i => (e g i).toIntertwiningMap) (fun j => (v₀ g j : ℂ)) f) =
      inducedBlockMap (B := permutedShape (S g) Fin.revPerm)
        (π := permutedBlocks Fin.revPerm (δ' g)) (π' := permutedBlocks Fin.revPerm (δ g))
        (fun i => (e g (Fin.revPerm⁻¹ i)).toIntertwiningMap)
        (permutedParameter Fin.revPerm (fun j => (v₀ g j : ℂ)))
        ((Q' g).value (fun j => (v₀ g j : ℂ)) f) :=
  normalizedValue_naturality.{u, v} F ψ ν Fin.revPerm (e g) (fun j => (v₀ g j : ℂ))
    ⟨Q g, (hQ g).1, (hQ g).2, rfl⟩ ⟨Q' g, (hQ' g).1, (hQ' g).2, rfl⟩ f

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The block equivalences descend to unique equivalences of the row images. -/
theorem existsUnique_descendsOnRows
    (hQ' : RegularRows F B S δ' (rowReversals B S) v₀ ψ ν Q')
    (hQ : RegularRows F B S δ (rowReversals B S) v₀ ψ ν Q) :
    ∃! b, DescendsOnRows.{u, v} F B S δ' δ v₀ Q' Q e b := by
  let := F.canonicalTopologicalData.topology
  have hnat := rowValue_naturality F ψ ν B S δ' δ v₀ Q' Q e hQ' hQ
  refine ⟨fun g => blockImageEquiv F.canonicalTopologicalData Fin.revPerm (v₀ g) (Q' g) (Q g)
      (e g) (hnat g),
    fun g f => blockImageEquiv_descends F.canonicalTopologicalData Fin.revPerm (v₀ g) (Q' g)
      (Q g) (e g) (hnat g) f,
    fun b hb => funext fun g =>
      blockImage_equiv_ext F.canonicalTopologicalData Fin.revPerm (v₀ g) (Q' g) (Q g)
        (fun f => (hb g f).trans (blockImageEquiv_descends F.canonicalTopologicalData Fin.revPerm
          (v₀ g) (Q' g) (Q g) (e g) (hnat g) f).symm)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The right rectangle for a descended family and the two reordering operators. -/
theorem rightRectangle_of_descends (r : Equiv.Perm (Fin (B.flatten S).length))
    (b : BlockEquivalences F.canonicalTopologicalData B
      (localImage.{u, max u v} F.canonicalTopologicalData B S δ' (rowReversals B S) v₀ Q')
      (localImage.{u, max u v} F.canonicalTopologicalData B S δ (rowReversals B S) v₀ Q))
    (hb : DescendsOnRows.{u, v} F B S δ' δ v₀ Q' Q e b)
    {A : ReorderingMap.{u, v} F (B.flatten S) (Parabolic.flattenedSmoothFamily F
      F.canonicalTopologicalData B S δ) (flatParameter B S (shiftedInner B S v₀ 0)) r}
    {A' : ReorderingMap.{u, v} F (B.flatten S) (Parabolic.flattenedSmoothFamily F
      F.canonicalTopologicalData B S δ') (flatParameter B S (shiftedInner B S v₀ 0)) r}
    (hA : IsReorderingValue.{u, v} F (B.flatten S)
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
      (flatParameter B S (shiftedInner B S v₀ 0)) r ψ ν A)
    (hA' : IsReorderingValue.{u, v} F (B.flatten S)
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ')
      (flatParameter B S (shiftedInner B S v₀ 0)) r ψ ν A') :
    RightRectangle.{u, v} F B (B.flatten S)
      (localImage.{u, max u v} F.canonicalTopologicalData B S δ' (rowReversals B S) v₀ Q')
      (localImage.{u, max u v} F.canonicalTopologicalData B S δ (rowReversals B S) v₀ Q)
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ')
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
      (flatParameter B S (shiftedInner B S v₀ 0)) r A' A
      (rowQuotient.{u, v} F B S δ' (rowReversals B S) v₀ Q' 0)
      (rowQuotient.{u, v} F B S δ (rowReversals B S) v₀ Q 0)
      (firstEquivalences.{u, v} F B S δ' δ e) b := by
  have h₁ := fun f => reordering_square F ψ ν (flatParameter B S (shiftedInner B S v₀ 0)) r
    (firstEquivalences.{u, v} F B S δ' δ e) hA hA' f
  have h₂ := fun f => rowQuotient_naturality F B S δ' δ v₀ Q' Q e b hb f
  exact rightRectangle_of F B (B.flatten S)
    (localImage.{u, max u v} F.canonicalTopologicalData B S δ' (rowReversals B S) v₀ Q')
    (localImage.{u, max u v} F.canonicalTopologicalData B S δ (rowReversals B S) v₀ Q)
    (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ')
    (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
    (flatParameter B S (shiftedInner B S v₀ 0)) r A' A
    (rowQuotient.{u, v} F B S δ' (rowReversals B S) v₀ Q' 0)
    (rowQuotient.{u, v} F B S δ (rowReversals B S) v₀ Q 0)
    (firstEquivalences.{u, v} F B S δ' δ e) b h₁ h₂

end Assembly

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- AGIKMS Theorem 3.4.2, right rectangle: the block equivalences descend uniquely to the
row images, the reordering operator of the primed family exists uniquely, and the induced
equivalences make both squares and the rectangle commute. -/
theorem rightRectangle : RightRectangleStatement.{u, v} := by
  unfold RightRectangleStatement
  intro p _ F ψ ν n B S δ' δ v₀ Q' Q e r _ _ _ hQ' hQ
  refine ⟨existsUnique_descendsOnRows F ψ ν B S δ' δ v₀ Q' Q e hQ' hQ, ?_⟩
  intro b hb A hA
  refine ⟨isReorderingValue_existsUnique.{u, v} F ψ ν (flatParameter B S (shiftedInner B S v₀ 0))
    r (firstEquivalences.{u, v} F B S δ' δ e) hA,
    fun A' hA' => ?_⟩
  exact rightRectangle_of_descends F ψ ν B S δ' δ v₀ Q' Q e r b hb hA hA'

end Langlands.Endoscopy.TwistedGL
