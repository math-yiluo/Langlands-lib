import Langlands.Stabilization.Geometric.LocalCompactTranslation
import Langlands.Stabilization.Geometric.LocalAuxiliaryProjectedSupport

/-! # Compact recursions for the individual difference on an auxiliary group -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.AuxiliaryProjection

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted Ordinary.Local
open Langlands.Global Endoscopy.Global AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open AuxiliaryHeight HarishChandraSchwartz TraceFormula.Ordinary
attribute [local instance] SourceCentre.testGroup twistedPointTotallyDisconnected

universe w r l a u v

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [CharZero k] {X M : SourceSpace k}
  {B : Type} [AddCommGroup B] {e : LocalWeightedDatum M (WeilAt k)}
  {H : AuxiliaryHeight e.Y B} {L : SourceLevi X M} {Z : FullCentre e.Y}
  {G : SourceCentre X} (P : AuxiliaryProjection L G e H Z)

/-- Pullback on source classes including the ratio of the central characters. -/
def pull (z : Z.lifts) : Module.End ℂ X.tests.Q :=
  (Z.ζ z : ℂ)⁻¹ • ((G.ζ (P.lift z) : ℂ) •
    CentralTranslation.invariantMap (G.measures (P.lift z)))

/-- The fixed-input conditions on a compact family on auxiliary arguments.
Only regular values enter the conditions. -/
structure CompactFamily (Ω : Set (Regular e.Y.φ))
    (U : Dist e.Y.tests →ₗ[ℂ] Dist X.tests) : Prop where
  shift : ∀ z p, p ∈ Ω → Z.shift z p ∈ Ω
  translates : ∀ z (p : Ω) x,
    U (e.Y.tests.eval (Z.shift z p.val)) x = U (e.Y.tests.eval p.val) (P.pull z x)
  support : SupportedOnCompact Z.lifts (fun p : Ω => H.regularFibre p.val)
    fun p x => U (e.Y.tests.eval p.val) x

namespace CompactFamily

variable {P} {Ω : Set (Regular e.Y.φ)} {U V : Dist e.Y.tests →ₗ[ℂ] Dist X.tests}

theorem sub (b : P.CompactFamily Ω U) (d : P.CompactFamily Ω V) :
    P.CompactFamily Ω (U - V) where
  shift := b.shift
  translates := by
    intro z p x
    simp only [LinearMap.sub_apply, b.translates z p, d.translates z p]
  support := by
    intro x
    obtain ⟨K,hK,h⟩ := b.support x
    obtain ⟨D,hD,g⟩ := d.support x
    refine ⟨K ∪ D, hK.union hD, fun p hd => ?_⟩
    exact sub_eq_zero.mpr ((h p (hd.mono_right (saturation_mono _ subset_union_left))).trans
      (g p (hd.mono_right (saturation_mono _ subset_union_right))).symm)

theorem covariance (b : P.CompactFamily Ω U) :
    P.Covariant Ω (U.comp (stableGeom e.Y).subtype) := by
  intro z p hp x
  change U (e.Y.tests.eval (Z.shift z p)) x =
    (Z.ζ z : ℂ)⁻¹ * ((G.ζ (P.lift z) : ℂ) * U (e.Y.tests.eval p) _)
  exact (b.translates z ⟨p,hp⟩ x).trans (by
    simp only [pull, LinearMap.smul_apply, map_smul, smul_eq_mul])

variable {Z₀ J : Type} {T : TranslatedUnipotent X Z₀ J}
  {m : StableCompactModification Ω (G.zeroTests T) H.orbital (fun p => H.eval p.val)}

/-- Pass from a compact family to the projected stable modification. -/
def projected (b : P.CompactFamily Ω U)
    (he : ∀ f (p : Ω), m.Shat f p = U (e.Y.tests.eval p.val)
      (P.input T (H.height (H.parameter.index p.val)) f).val) :
    P.CompactRow T m where
  U := U.comp (stableGeom e.Y).subtype
  shift := b.shift
  covariance := b.covariance
  support := b.support
  computes := he

variable {Λ : Type w} [PartialOrder Λ] [Fintype Λ]
  (hs : ∀ z p, p ∈ Ω → Z.shift z p ∈ Ω)

theorem ordinary {A : Λ → Tests.{u,v}} {cI : Ω → CompactSystem.Row A ℂ}
    (I : Dist M.tests →ₗ[ℂ] Dist X.tests)
    (b : CompactRows Z.lifts (fun p : Ω => H.regularFibre p.val) A cI)
    (τ : ∀ z, b.Translation (fun p : Ω => ⟨Z.shift z p.val, hs z p.val p.property⟩))
    (j : Λ) (q : X.tests.Q →ₗ[ℂ] (A j).Q)
    (hq : ∀ z x, (τ z).pull j (q x) = q (P.pull z x))
    (he : ∀ (p : Ω) x, I (e.transfer.dualMap (e.Y.tests.eval p.val)) x = cI p j (q x)) :
    P.CompactFamily Ω (I.comp e.transfer.dualMap) where
  shift := hs
  translates := by
    intro z p x
    exact (he ⟨_,hs z _ p.property⟩ x).trans (((τ z).ordinary p j (q x)).trans
      ((congrArg (cI p j) (hq z x)).trans (he p _).symm))
  support := b.ordinary j q he

theorem individual {A D : Λ → Tests.{0,0}} {W : Type a} [Group W] [TopologicalSpace W]
    (S : StableSystem.{0,0,w,r,a} A D W) (R : EndoscopicFamily.{0,0,w,a,l} X.tests D W)
    (I : ∀ j, Dist e.Y.tests →ₗ[ℂ] Dist (A j))
    (b : CompactRows Z.lifts (fun p : Ω => H.regularFibre p.val) A
      (fun p j => I j (e.Y.tests.eval p.val)))
    (τ : ∀ z, b.Translation (fun p : Ω => ⟨Z.shift z p.val, hs z p.val p.property⟩))
    (lower : ∀ z, (τ z).Lower S)
    (hd : ∀ (p : Ω) s, S.Descends (fun j => I j (e.Y.tests.eval p.val)) (R.groupAt s))
    (tr : ∀ z s x, S.proj (R.groupAt s)
      ((τ z).pull (R.groupAt s) (S.lift (R.groupAt s) (R.transfer s x))) =
        R.transfer s (P.pull z x)) :
    P.CompactFamily Ω (R.compactIntegral S I) where
  shift := hs
  translates := fun z p x => (τ z).individual S R I (fun p : Ω => e.Y.tests.eval p.val)
    (lower z) hd (P.pull z) (tr z) p x
  support := CompactRows.individual S R I (fun p : Ω => e.Y.tests.eval p.val) b

end CompactFamily
end Langlands.Stabilization.Geometric.AuxiliaryProjection
