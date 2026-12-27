import Langlands.Endoscopy.Weighted.GenericTruncatedTrace

/-! # Lattice translations and the choice of base chamber -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GMFamily MeasureTheory
open scoped Classical Pointwise
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Truncation
variable {V : Type*} [AddCommGroup V] (Γ : AddSubgroup V)

/-- Reindex all lattice hits, including the case of an infinite hit count. -/
theorem hits_translate (K : Set V) {t : V} (ht : t ∈ Γ) (ξ : V) :
    hits Γ (t +ᵥ K) ξ = hits Γ K ξ := by
  let a : Γ := ⟨t, ht⟩
  unfold hits
  rw [← (Equiv.addLeft a).tsum_eq]
  refine tsum_congr fun γ => ?_
  have he : (Equiv.addLeft a γ) +ᵥ ξ = t + (γ +ᵥ ξ) := add_assoc t γ.val ξ
  rw [he]
  change ((t + ·) '' K).indicator 1 (t + (γ +ᵥ ξ)) = _
  simp only [Set.indicator, Set.mem_image, add_right_inj, exists_eq_right, Pi.one_apply]

end Truncation

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {R : Finset E}

namespace HeightBlock
variable (B : HeightBlock.{u,v,w} a) (P : parabolics R a) (L : Submodule ℝ E)
  (Q : Finset E) (Γ : AddSubgroup ↥(a ⊓ Lᗮ))

/-- Integrality is needed only for the projection of the subtracted height. -/
def IntegralBase : Prop :=
  ∀ c t, (a ⊓ Lᗮ).orthogonalProjectionOnto (B.H c t P.val).val ∈ Γ

theorem based_faceBody (c : B.C) (t : B.X c) : (B.based P).faceBody R L Q c t =
    (a ⊓ Lᗮ).orthogonalProjectionOnto (B.H c t P.val).val +ᵥ B.faceBody R L Q c t := by
  let V := a ⊓ Lᗮ
  let Y := fun S : {S : parabolics R a // Q ⊆ S.val} =>
    V.orthogonalProjectionOnto ((-(B.H c t)) S.val.val).val
  let b := V.orthogonalProjectionOnto (B.H c t P.val).val
  unfold faceBody
  rw [← convexHull_vadd]
  apply congrArg (convexHull ℝ)
  change _ = (b + ·) '' Set.range Y
  rw [← Set.range_comp']
  apply congrArg Set.range
  funext S
  simp only [based, S.val.property, ite_true, Pi.neg_apply, neg_sub, b, Y]
  rw [sub_eq_add_neg, Submodule.coe_add, map_add]

variable {B P L Γ}

theorem IntegralBase.truncatedFace (h : B.IntegralBase P L Γ) (c : B.C) (ξ : ↥(a ⊓ Lᗮ)) :
    (B.based P).truncatedFace R L Q Γ c ξ = B.truncatedFace R L Q Γ c ξ := by
  unfold HeightBlock.truncatedFace
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  have he : Truncation.weight Γ ((B.based P).faceBody R L Q c t) ξ =
      Truncation.weight Γ (B.faceBody R L Q c t) ξ := by
    simp only [B.based_faceBody P L Q c t, Truncation.weight, Truncation.hits_translate Γ _ (h c t)]
  exact congrArg (fun r : ℝ => (r : ℂ) * B.f c t) he

end HeightBlock

namespace LeviBlock.TruncationData
variable {ι : Type*} [Fintype ι] [PartialOrder ι] [OrderBot ι] [OrderTop ι] {G : LeviSpaces ι E}
  {T : LeviRootRow G ⊤} {B : LeviBlock.{u,v,w} T} {N : ι} [MeasurableSpace E] [BorelSpace E]
  (A : B.TruncationData N)

/-- With integral projected base heights one can use the unmodified heights in
all the twisted mass equations. -/
theorem spectrum_iff (h : B.block.IntegralBase A.P (G.flat N) A.Γ) (b : ℂ) (q r : ℕ)
    (ξ : ↥(G.flat ⊥ ⊓ (G.flat N)ᗮ)) (z : ℂ) :
    A.Spectrum b q r ξ z ↔ ClassSpectrum A.i
      (fun c => B.block.truncatedMass T.R (G.flat N) A.Q A.Γ A.i A.χ b q r c ξ) A.χ z := by
  have he : (fun c => (B.based A.P).block.truncatedMass T.R (G.flat N) A.Q A.Γ A.i A.χ b q r c ξ) =
      fun c => B.block.truncatedMass T.R (G.flat N) A.Q A.Γ A.i A.χ b q r c ξ := by
    funext c
    simp only [LeviBlock.based, HeightBlock.truncatedMass, h.truncatedFace A.Q c ξ]
  exact iff_of_eq (congrArg (fun f => ClassSpectrum A.i f A.χ z) he)

end LeviBlock.TruncationData
end Langlands.Endoscopy.Weighted
