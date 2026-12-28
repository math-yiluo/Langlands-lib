import Langlands.Endoscopy.SimultaneousTransfer.LocalCoordinates

/-! # Test functions on the inducing Levi from the twisted kernel -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.InductionEntries

open GroupScheme Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}

/-- Each column is indexed by a compact point. The character of this
point is inserted at integration, separately from the entry. -/
def Values (L : SourceLevi X M) (f : SchwartzBruhat (rationalPoints X.G))
    (B : rationalPoints X.G → L.L.chart.K → SchwartzBruhat (rationalPoints M.G)) : Prop :=
  ∀ x k m, B x k m = (L.L.chart.root m : ℂ) * ∫ u : L.L.chart.U,
    f (x⁻¹ * (rationalTwist X.α).right (L.L.chart.j m) (u.val * k.val)) ∂L.L.chart.du

/-- Normalization, existence, uniform level, covariance on the section
variable and recovery of the normalized constant term on the diagonal. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M) (f : SchwartzBruhat (rationalPoints X.G)),
    let C := L.L.chart
    (∀ b m, (C.root (b * m) : ℂ) = ((C.root b : ℂ) / (C.root 1 : ℂ)) * C.root m) ∧
    (∃! B, Values L f B) ∧
    ∀ B, Values L f B →
      (∃ J : OpenSubgroup (rationalPoints X.G), IsCompact (J : Set (rationalPoints X.G)) ∧
        (∀ x k h, h ∈ J → B (x * h) k = B x k) ∧
        (∀ x k (h : C.K), h.val ∈ J → B x (k * h) = B x k)) ∧
      (∀ b (a : C.U) x k m, B (C.i b * a.val * x) k (b * m) =
        ((C.root b : ℂ) / (C.root 1 : ℂ)) * B x k m) ∧
      ∀ m, C.constant X.D.ω f m =
        ∫ k : C.K, (X.D.ω k.val : ℂ) * B k.val k m ∂C.dk

#check Statement

end Langlands.Stabilization.Local.InductionEntries
