import Langlands.Stabilization.Descent.ParticularBlocks
import Langlands.Endoscopy.MW.PinnedTwistProof
import Langlands.GroupScheme.Reductive.StarActionContinuityProof

/-! # Common finite blocks and their normalized Weil chart -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3200
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.ParticularDual

open GroupScheme GeometricCoefficients Endoscopy Endoscopy.LocalDuality
open Endoscopy.Generic Endoscopy.Parameter Elliptic.DualModelConstruction

attribute [local instance] affine finiteType Endoscopy.MW.geometricAffine

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

private theorem starKernel (d : GaloisPinningData F (AlgebraicClosure F) G) :
    IsOpen ((pinningStar d).ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) ∧
      (pinningStar d).ker.FiniteIndex := by
  obtain ⟨K, hK, hfix⟩ := starActionContinuity F (AlgebraicClosure F) G d
  have hle : K.fixingSubgroup ≤ (pinningStar d).ker := by
    intro τ hτ
    exact (hfix τ ((IntermediateField.mem_fixingSubgroup_iff K τ).mp hτ)).2
  have : K.fixingSubgroup.FiniteIndex := by
    constructor
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  exact ⟨Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen K),
    Subgroup.finiteIndex_of_le hle⟩

private theorem exists_blocks (d : GaloisPinningData F (AlgebraicClosure F) G)
    (θ : G ≅ G) (hθ : SimultaneousTransfer.FiniteGeometricOuterOrder θ) :
    Nonempty (Blocks d θ) := by
  classical
  let f := pinningStar d
  have : f.ker.FiniteIndex := (starKernel d).2
  have : Finite f.range :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange f).toEquiv
  let a := (Endoscopy.MW.pinnedTwist d θ)⁻¹
  let H := Subgroup.zpowers a
  have : Finite H := finite_zpowers.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ((Endoscopy.MW.pinnedTwist.finiteOrder d θ).mp hθ)).inv
  have comm : ∀ x : H, ∀ y : f.range, Commute (H.subtype x) (f.range.subtype y) := by
    rintro ⟨x, hx⟩ ⟨_, τ, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact (Endoscopy.MW.pinnedTwist.star d θ τ).inv_left.zpow_left k
  let := Fintype.ofFinite (H × f.range)
  let p : H × f.range := (⟨a, Subgroup.mem_zpowers a⟩, 1)
  refine ⟨{
    Q := H × f.range
    φ := H.subtype.noncommCoprod f.range.subtype comm
    q := (1 : Field.absoluteGaloisGroup F →* H).prod f.rangeRestrict
    p := p
    star := fun _ => one_mul _
    kernel := ?_
    twist := mul_one _
    commute := ?_ }⟩
  · intro τ hτ
    exact MonoidHom.mem_ker.mpr (Prod.ext rfl (Subtype.ext (MonoidHom.mem_ker.mp hτ)))
  · intro τ
    change (p.1 * 1, 1 * f.rangeRestrict τ) = (1 * p.1, f.rangeRestrict τ * 1)
    rw [one_mul, mul_one, one_mul, mul_one]

variable {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}

private theorem section_spec (B : Blocks d θ) (π : W →ₜ* Field.absoluteGaloisGroup F) :
    let σ := (blockShift (pinningDatum d)).comp (B.q.comp π.toMonoidHom)
    Continuous σ ∧ ∀ w, pinningStar d (π w) = 1 → σ w = 1 := by
  intro σ
  have normalized (w : W) (hw : pinningStar d (π w) = 1) : σ w = 1 := by
    have hq : B.q (π w) = 1 := B.kernel (MonoidHom.mem_ker.mpr hw)
    exact (congrArg (blockShift (pinningDatum d)) hq).trans (map_one _)
  let ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) := π
  refine ⟨continuous_of_le_ker σ ((pinningStar d).ker.comap ρ.toMonoidHom)
    ((starKernel d).1.preimage ρ.continuous) ?_, normalized⟩
  exact fun w hw => normalized w hw

set_option maxHeartbeats 3500000 in
private theorem realize_blocks (B : Blocks d θ) (π : W →ₜ* Field.absoluteGaloisGroup F) :
    let M := lgroup (pinningDatum d) B.φ (B.q.comp π.toMonoidHom)
    let t : ComplexGL M.n := blockShift (pinningDatum d) B.p
    ∀ (hc : ∀ x ∈ M.group, (t, (1 : W)) * x * (t, (1 : W))⁻¹ ∈ M.group)
      (hi : ∀ x ∈ M.group, (t, (1 : W))⁻¹ * x * (t, (1 : W)) ∈ M.group),
    ∃ C : Endoscopy.MW.MatrixChart d π θ, C.L = ⟨M, t, hc, hi⟩ ∧
      (∀ w, pinningStar d (π w) = 1 → C.σ w = 1) ∧
      HEq C.R (bigRep (pinningDatum d) B.φ) ∧
      ∀ w, HEq (C.σ w) (blockShift (pinningDatum d) (B.q (π w))) := by
  intro M t hc hi
  let D := pinningDatum d
  let C : Endoscopy.MW.MatrixChart d π θ := {
    L := ⟨M, t, hc, hi⟩
    R := bigRep D B.φ
    closed := isClosedSubgroup_bigRep D B.φ
    faithful := rep_injective D B.φ
    σ := (blockShift D).comp (B.q.comp π.toMonoidHom)
    continuous := (section_spec B π).1
    mem := mem_lgroupCarrier D B.φ (B.q.comp π.toMonoidHom)
    weil := by
      intro w x
      have h := blockShift_conj D B.φ (B.q (π w)) x
      rw [B.star] at h
      exact h
    twist := by
      intro x
      have h := blockShift_conj D B.φ B.p x
      rw [B.twist] at h
      exact h
    commute := fun w => (B.commute (π w)).map (blockShift D)
    finite := by
      obtain ⟨n, hn, he⟩ := (isOfFinOrder_of_finite B.p).exists_pow_eq_one
      refine ⟨n, hn, ?_⟩
      change blockShift D B.p ^ n = 1
      rw [← map_pow, he, map_one] }
  exact ⟨C, rfl, (section_spec B π).2, HEq.refl (bigRep D B.φ),
    fun w => HEq.refl (blockShift D (B.q (π w)))⟩

/-- Keep the normalizing proofs of the supplied twisted group while identifying
its two data fields with the prescribed Weil pullback and shift. -/
private theorem chart_on_pullback (B : Blocks d θ) (π : W →ₜ* Field.absoluteGaloisGroup F)
    (L : Data.TwistedMatrixLGroup W)
    (hL : L.toMatrixLGroup = B.coordinates.L.weilPullback π.toMonoidHom)
    (ht : HEq L.twist B.coordinates.t) :
    ∃ C : Endoscopy.MW.MatrixChart d π θ, C.L = L ∧
      (∀ w, pinningStar d (π w) = 1 → C.σ w = 1) ∧
      HEq C.R (bigRep (pinningDatum d) B.φ) ∧
      ∀ w, HEq (C.σ w) (blockShift (pinningDatum d) (B.q (π w))) := by
  rcases L with ⟨M, t, hconj, hinv⟩
  change M = _ at hL
  subst M
  change HEq t _ at ht
  obtain rfl := eq_of_heq ht
  exact realize_blocks B π hconj hinv

theorem blocks : BlocksStatement := by
  refine ⟨exists_blocks, ?_⟩
  intro F _ _ X d B h
  obtain ⟨hL, ht⟩ := Coordinates.mk.inj h
  obtain ⟨C, same, normalized, hR, hσ⟩ := chart_on_pullback B X.base.projection X.L
    (congrArg (fun M => M.weilPullback X.base.projection.toMonoidHom) hL) ht
  exact ⟨⟨C, same, normalized⟩, hR, hσ⟩

end Langlands.Stabilization.Descent.ParticularDual
