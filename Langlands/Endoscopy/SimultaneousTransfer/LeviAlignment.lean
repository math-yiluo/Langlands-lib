import Langlands.Endoscopy.MW.LeviNorm
import Langlands.Endoscopy.SimultaneousTransfer.LeviStrong

/-! # Aligned norm charts and Levi matching at a fixed target -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme GaloisPointComparison TwistedTransferFactor
open scoped PointInstances

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] {G M H K : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom M.X.hom] [IsAffineHom K.X.hom]
  {α : G ≅ G} {β : M ≅ M} {θ : H ≅ H} {σ : K ≅ K}
  {N : NormData α θ} {n : NormData β σ}

local notation "Ω" => AlgebraicClosure F
local notation "up" => baseChangeBasePoint (toAlgebraicClosure F)
local notation "gal" => rationalConjugate F (AlgebraicClosure F)

theorem NormChart.Related.source_of_conj {C : NormChart α θ} {δ : rationalPoints H}
    {x y : rationalPoints G} (h : C.Related δ x) {g : rationalPoints G}
    (hg : (rationalTwist α).conj g y = x) : C.Related δ y := by
  obtain ⟨t, a, b, ha, hb⟩ := h
  refine ⟨t, a * g⁻¹, b, ?_, hb⟩
  rw [TwistedSpace.conj_mul, ha, ← hg, ← TwistedSpace.conj_mul, mul_inv_cancel]
  exact ((rationalTwist α).centralizer _).one_mem

theorem NormData.Related.source_of_conj {δ : rationalPoints H}
    {x y : rationalPoints G} (h : N.Related δ x) {g : rationalPoints G}
    (hg : (rationalTwist α).conj g y = x) : N.Related δ y := by
  have he := StableRepresentatives.conj_ext α g y
  rw [hg, rationalExtend_eq_baseChangeBasePoint, rationalExtend_eq_baseChangeBasePoint,
    rationalExtend_eq_baseChangeBasePoint] at he
  exact NormChart.Related.source_of_conj (C := N.chart) (δ := up H δ) (x := up G x)
    (y := up G y) (g := up G g) h he.symm

variable [TopologicalSpace F] [IsAffine G.X.left] [IsAffine M.X.left]
  [IsAffine H.X.left] [IsAffine K.X.left]
  {L : LeviCoordinates α β} {U : LeviCoordinates θ σ}

/-- Keep the specified embedding and the translation of its twisted origin. -/
def LeviCoordinates.normInclusion (L : LeviCoordinates α β) : MW.LeviNorm.Inclusion α β :=
  ⟨L.levi ≫ L.incl, L.z, L.twist⟩

namespace LeviMatching
variable [CharZero F]

/-- Extract both geometric inputs for the rational descent of matching classes. -/
theorem forward_of_aligned (compare : MW.LeviNormStatement.{u})
    (align : MW.LeviNorm.Aligned L.normInclusion U.normInclusion n.chart N.chart)
    (desc : MW.LeviNorm.Descends n.chart) : Forward L U N n ∧ n.GaloisStable := by
  have h := compare L.normInclusion U.normInclusion n.chart N.chart n.weyl N.weyl align
  constructor
  · intro t
    exact (h.1 _ _ ⟨t, 1, 1, ((rationalTwist (geometricTwist β)).centralizer _).one_mem,
      ((rationalTwist (geometricTwist σ)).centralizer _).one_mem⟩).1
  · intro δ p hp τ
    have he := ((h.2.1 τ).2.2 (desc τ) (up K δ)).1
    have hf := rationalConjugate_rationalExtend F Ω K τ δ
    rw [rationalExtend_eq_baseChangeBasePoint] at hf
    rw [hf] at he
    change gal M τ p ∈ classImage n.chart (up K δ)
    rw [← he]
    exact ⟨p, hp, rfl⟩

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]

/-- On the regular ambient source, the norm relation at a fixed semisimple
Levi target is exactly the rational saturation of the Levi norm relation. -/
theorem Forward.related_iff (h : Forward L U N n) (stable : n.GaloisStable)
    {δ : rationalPoints K} (hs : TwistedSemisimple σ δ) (y : Regular α) :
    N.Related (U.chart.j δ) y.val ↔
      ∃ x : Regular β, n.Related δ x.val ∧ ∃ g, (rationalTwist α).conj g y.val = L.chart.j x.val := by
  refine ⟨h.conjugate stable hs y, ?_⟩
  rintro ⟨x, hx, g, hg⟩
  exact (h.rational hx).source_of_conj hg

theorem related_iff_of_aligned (compare : MW.LeviNormStatement.{u})
    (align : MW.LeviNorm.Aligned L.normInclusion U.normInclusion n.chart N.chart)
    (desc : MW.LeviNorm.Descends n.chart)
    {δ : rationalPoints K} (hs : TwistedSemisimple σ δ) (y : Regular α) :
    N.Related (U.chart.j δ) y.val ↔
      ∃ x : Regular β, n.Related δ x.val ∧ ∃ g, (rationalTwist α).conj g y.val = L.chart.j x.val := by
  obtain ⟨h, stable⟩ := forward_of_aligned compare align desc
  exact h.related_iff stable hs y

end LeviMatching
end Langlands.Endoscopy.SimultaneousTransfer
