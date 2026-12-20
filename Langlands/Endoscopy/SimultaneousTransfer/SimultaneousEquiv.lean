import Langlands.Endoscopy.SimultaneousTransfer.FilteredImage
import Langlands.Endoscopy.SimultaneousTransfer.ProjectionInjective

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.Layers.Comparison

universe u v w
variable {D : Diagram.{u,v,w}} {L : Layers D}
  {T : D.source.Q →ₗ[ℂ] D.Elliptic} {U : D.source.Q →ₗ[ℂ] D.Extended}
  (c : L.Comparison T U)

/-- Restrict the codomain of the extended transfer to simultaneous families. -/
def simultaneousMap : D.source.Q →ₗ[ℂ] D.simultaneous :=
  U.codRestrict D.simultaneous c.mem_simultaneous

@[simp] theorem project (x : D.source.Q) : D.projection (c.simultaneousMap x) = T x := c.top x

theorem surjective (cov : D.Covered) (image : LinearMap.range T = D.projected) :
    Function.Surjective c.simultaneousMap := by
  intro y
  have hy : D.projection y ∈ LinearMap.range T := image.symm ▸ (show D.projection y ∈ D.projected from
    ⟨y, rfl⟩)
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, projectionInjective D cov ((c.project x).trans hx)⟩

include c in
theorem extended_range (cov : D.Covered) (image : LinearMap.range T = D.projected) :
    LinearMap.range U = D.simultaneous := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact c.mem_simultaneous x
  · intro y hy
    obtain ⟨x, hx⟩ := c.surjective cov image ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩

/-- The extension of transfer as a linear equivalence. -/
def equiv (cov : D.Covered) (image : D.Image T) : D.source.Q ≃ₗ[ℂ] D.simultaneous :=
  LinearEquiv.ofBijective c.simultaneousMap ⟨fun x y h => image.1 (by
    rw [← c.project x, ← c.project y, h]), c.surjective cov image.2.1⟩

@[simp] theorem equiv_apply (cov : D.Covered) (image : D.Image T) (x : D.source.Q) :
    (c.equiv cov image x).val = U x := rfl

/-- Proper coordinates of the inverse recover transfers of constant terms. -/
theorem inverse_levi (cov : D.Covered) (image : D.Image T) (y : D.simultaneous)
    (p : D.Proper) (i : D.Plus) (h : L.label i = some p) :
    L.transfer p i h (D.constant p ((c.equiv cov image).symm y)) = y.val i := by
  rw [← c.levi, ← c.equiv_apply cov image, LinearEquiv.apply_symm_apply]

include c in
/-- For every degree cutoff, vanishing of all higher proper coordinates is
reflected by transfer under detection on the proper cuspidal pieces. -/
theorem below_iff (grade : L.SourceGrading) (detect : L.ProperDetection) (n : ℕ) (x : D.source.Q) :
    L.targetBelow n (U x) ↔ L.sourceBelow n x := by
  constructor
  · intro h
    have lower (k : ℕ) : L.sourceBelow k x → L.sourceBelow n x := by
      induction k with
      | zero => exact fun h0 p _ => h0 p (Nat.zero_le _)
      | succ k ih =>
        intro hk
        by_cases kn : k < n
        · exact fun p hp => hk p (le_trans kn hp)
        apply ih
        apply grade.detect k x hk
        intro p
        apply detect p.val p.property.1 _ (grade.leading k x hk p)
        intro i
        rw [← c.levi]
        exact h p.val i.val i.property (p.property.2.symm ▸ le_of_not_gt kn)
    obtain ⟨N, hN⟩ := L.bounded
    exact lower N fun p hp => ((hN p).not_ge hp).elim
  · intro h p i hi hn
    rw [c.levi x p i hi, h p hn, map_zero]

theorem inverse_cuspidal (cov : D.Covered) (image : D.Image T) (grade : L.SourceGrading)
    (detect : L.ProperDetection) (y : D.simultaneous) :
    (c.equiv cov image).symm y ∈ D.cuspidal ↔ L.targetBelow 0 y.val := by
  have h := c.below_iff grade detect 0 ((c.equiv cov image).symm y)
  rw [← c.equiv_apply cov image, LinearEquiv.apply_symm_apply] at h
  rw [h, Diagram.cuspidal, Submodule.mem_iInf]
  exact ⟨fun hx p _ => LinearMap.mem_ker.mp (hx p), fun hx p =>
    LinearMap.mem_ker.mpr (hx p (Nat.zero_le _))⟩

end Langlands.Endoscopy.SimultaneousTransfer.Layers.Comparison
