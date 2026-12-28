import Langlands.Stabilization.Geometric.LeviRegularRows

/-! Stable test classes determined by the measured ordinary orbit sums. -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u w
namespace Langlands.Stabilization.Geometric.LeviMeasuredPlaces
open GeometricTests RegularOrbit

section Algebra
variable {A X Y : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (p : A →ₗ[ℂ] X) (q : A →ₗ[ℂ] Y)

private def induced (h : LinearMap.ker p ≤ LinearMap.ker q) : LinearMap.range p →ₗ[ℂ] Y :=
  ((LinearMap.ker p).liftQ q h).comp p.quotKerEquivRange.symm.toLinearMap

private theorem induced_apply (h : LinearMap.ker p ≤ LinearMap.ker q) (x : A) :
    induced p q h (p.rangeRestrict x) = q x :=
  congrArg ((LinearMap.ker p).liftQ q h) (p.quotKerEquivRange_symm_apply_image x ⟨x,rfl⟩)

private def sameImage (h : LinearMap.ker p = LinearMap.ker q) :
    LinearMap.range p ≃ₗ[ℂ] LinearMap.range q := by
  have hk : LinearMap.ker p ≤ LinearMap.ker q.rangeRestrict := by
    intro x hx
    exact Subtype.ext (show q x = 0 from h.le hx)
  let f := induced p q.rangeRestrict hk
  have he (x : A) : f (p.rangeRestrict x) = q.rangeRestrict x := induced_apply _ _ _ x
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro a b hab
    obtain ⟨x,rfl⟩ := LinearMap.range_eq_top.mp p.range_rangeRestrict a
    obtain ⟨y,rfl⟩ := LinearMap.range_eq_top.mp p.range_rangeRestrict b
    rw [he,he] at hab
    have hxy : x - y ∈ LinearMap.ker q := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact congrArg Subtype.val hab
    apply Subtype.ext
    exact sub_eq_zero.mp ((map_sub p x y).symm.trans (LinearMap.mem_ker.mp (h.ge hxy)))
  · intro b
    obtain ⟨y,rfl⟩ := LinearMap.range_eq_top.mp q.range_rangeRestrict b
    exact ⟨_,he y⟩

private theorem sameImage_apply (h : LinearMap.ker p = LinearMap.ker q) (x : A) :
    sameImage p q h (p.rangeRestrict x) = q.rangeRestrict x := by
  exact induced_apply p q.rangeRestrict
    (by intro y hy; exact Subtype.ext (show q y = 0 from h.le hy)) x

end Algebra

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {ζ : W.Character} {V : Finset (Place F)}
    {K : ArchCompact W V} (D : LeviMeasuredPlaces.{u,w} ζ K)
    (T : GeometricTests ζ V)

/-- Full tests whose actual restriction belongs to the geometric test space. -/
def commonTests : Submodule ℂ D.fullSpace := T.space.comap D.restrictHeight

def asTest : D.commonTests T →ₗ[ℂ] T.space :=
  (D.restrictHeight.comp (D.commonTests T).subtype).codRestrict T.space fun f => f.property

variable {T} (B : DistributionBasis ζ V T)

def stableClass : D.commonTests T →ₗ[ℂ] (T.space ⧸ B.stablyNull) :=
  B.stablyNull.mkQ.comp (D.asTest T)

variable {D B} (N : B.RegularNormalization) (C : ∀ δ, D.FactorChoice δ)
    (frame : HaarFrame.{u})

def measuredSums : D.commonTests T →ₗ[ℂ] (ζ.RegularStableClass V → ℂ) :=
  (factorSums N C frame).comp ((D.heightTests T.arch frame).classOf.comp
    (D.restrictHeight.rangeRestrict.comp (D.commonTests T).subtype))

theorem measuredSums_kernel :
    LinearMap.ker (measuredSums N C frame) = LinearMap.ker (D.stableClass B) := by
  ext f
  change (D.heightTests T.arch frame).classOf (D.restrictHeight.rangeRestrict f.val) ∈
      LinearMap.ker (factorSums N C frame) ↔ D.asTest T f ∈ LinearMap.ker B.stablyNull.mkQ
  rw [Submodule.ker_mkQ]
  exact (factorSums_kernel N C frame (D.restrictHeight.rangeRestrict f.val) f.property).symm

set_option maxHeartbeats 900000 in
/-- The range of measured sums realizes the image in the stable test quotient. -/
def stableEquiv :
    LinearMap.range (measuredSums N C frame) ≃ₗ[ℂ] LinearMap.range (D.stableClass B) := by
  let e := sameImage (A := ↥(D.commonTests T)) (X := ζ.RegularStableClass V → ℂ)
    (Y := T.space ⧸ B.stablyNull) (measuredSums N C frame) (D.stableClass B)
    (measuredSums_kernel N C frame)
  exact e

set_option maxHeartbeats 900000 in
theorem stableEquiv_apply (f : D.commonTests T) :
    stableEquiv N C frame ((measuredSums N C frame).rangeRestrict f) =
      (D.stableClass B).rangeRestrict f := by
  have h := sameImage_apply (A := ↥(D.commonTests T)) (X := ζ.RegularStableClass V → ℂ)
    (Y := T.space ⧸ B.stablyNull) (measuredSums N C frame) (D.stableClass B)
    (measuredSums_kernel N C frame) f
  exact h

/-- All stable basis evaluations on the image of the measured sums. -/
def stableCoordinates :
    LinearMap.range (measuredSums N C frame) →ₗ[ℂ] (↥B.Δ → ℂ) :=
  LinearMap.pi fun b => (B.stablyNull.liftQ (B.endoscopic b.val) b.property).comp
    ((LinearMap.range (D.stableClass B)).subtype.comp (stableEquiv N C frame).toLinearMap)

theorem stableCoordinates_apply (f : D.commonTests T) (b : ↥B.Δ) :
    stableCoordinates N C frame ((measuredSums N C frame).rangeRestrict f) b =
      B.endoscopic b.val (D.asTest T f) := by
  change B.stablyNull.liftQ (B.endoscopic b.val) b.property
    (stableEquiv N C frame ((measuredSums N C frame).rangeRestrict f)).val = _
  rw [stableEquiv_apply]
  rfl

theorem stableCoordinates_unique
    (L : LinearMap.range (measuredSums N C frame) →ₗ[ℂ] (↥B.Δ → ℂ))
    (h : ∀ f b, L ((measuredSums N C frame).rangeRestrict f) b =
      B.endoscopic b.val (D.asTest T f)) : L = stableCoordinates N C frame := by
  apply LinearMap.ext
  intro x
  obtain ⟨f,rfl⟩ := LinearMap.range_eq_top.mp (measuredSums N C frame).range_rangeRestrict x
  exact funext fun b => (h f b).trans (stableCoordinates_apply N C frame f b).symm

section Rows
variable (r : ∀ (δ : ζ.RegularStableClass V) (i : V), ↥(factors δ i) → ℂˣ)
    (hd : ∀ δ (p : Box δ), RegularOrbit.Admissible (ζ := ζ) (V := V) δ p)
    (a : ζ.RegularStableClass V → ℂˣ)
    (hr : ∀ δ (p : FactorChoice.Allowed δ),
      (C δ).ratio N p = a δ * ∏ i, r δ i (p.val i))

def diagonalValues (frame : HaarFrame.{u}) (r : ∀ (δ : ζ.RegularStableClass V) (i : V),
    ↥(factors δ i) → ℂˣ) (a : ζ.RegularStableClass V → ℂˣ) :
    (D.fullRows (I := fun _ => ζ.RegularStableClass V) (regularRows C r) frame).Q →ₗ[ℂ]
      (ζ.RegularStableClass V → ℂ) :=
  LinearMap.pi fun δ => (a δ : ℂ)⁻¹ •
    (D.fullRows (I := fun _ => ζ.RegularStableClass V) (regularRows C r) frame).eval (fun _ => δ)

include hd hr in
theorem diagonalValues_apply (f : D.commonTests T) :
    diagonalValues C frame r a
      ((D.fullRows (I := fun _ => ζ.RegularStableClass V) (regularRows C r) frame).classOf f.val) =
      measuredSums N C frame f := by
  funext δ
  have h := diagonal_regularRows C r δ N frame (hd δ) (a δ) (hr δ)
    ((D.fullTests frame).classOf f.val)
  exact (congrArg ((a δ : ℂ)⁻¹ * ·) h).trans (inv_mul_cancel_left₀ (Units.ne_zero _) _)

include hd hr in
theorem stableCoordinates_of_rows (x : LinearMap.range (measuredSums N C frame))
    (f : D.commonTests T)
    (hx : diagonalValues C frame r a
      ((D.fullRows (I := fun _ => ζ.RegularStableClass V) (regularRows C r) frame).classOf f.val) =
        x.val) (b : ↥B.Δ) :
    stableCoordinates N C frame x b = B.endoscopic b.val (D.asTest T f) := by
  have h : (measuredSums N C frame).rangeRestrict f = x :=
    Subtype.ext ((diagonalValues_apply N C frame r hd a hr f).symm.trans hx)
  rw [← h,stableCoordinates_apply]

end Rows
end Langlands.Stabilization.Geometric.LeviMeasuredPlaces
