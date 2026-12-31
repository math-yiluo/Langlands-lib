import Langlands.Stabilization.Ordinary.Spectral.SourceRemainder
import Langlands.Stabilization.Ordinary.Spectral.SourceCentralSpectrum

/-! # The local factors in the minimal Levi product argument -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2300000

open CategoryTheory MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Classical Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

open CentralTranslation
universe v u

attribute [local instance] sourceSupportedGroup

/-- A finite place, its central character, translated unipotent basis and
spectral coordinates. The allowed labels can be restricted at this place. -/
structure SourceFactor where
  F : Type
  [field : Field F]
  [valuation : ValuativeRel F]
  [top : TopologicalSpace F]
  [localField : IsNonarchimedeanLocalField F]
  [charZero : CharZero F]
  X : SourceSpace F
  C : SourceCentre X
  hα : X.α = Iso.refl X.G
  H : SourceHeight X
  meas : ∀ z : centralPoints X.G, Measures X z
  J : Type
  b : Module.Basis J ℂ (sourceOver X {1})
  induced : Set J
  Idx : Type u
  I : Idx → Type
  [finiteI : ∀ i, Fintype (I i)]
  ψ : ∀ i, (I i → ℂˣ) → Distribution (rationalPoints X.G)
  d : ∀ i, I i → SourceFreeHeight C
  W : Idx → Type
  [group : ∀ i, Group (W i)]
  [action : ∀ i, MulAction (W i) (I i → ℂˣ)]
  [finiteW : ∀ i, Fintype (W i)]
  P : Set Idx
  s : Set Idx
  tori : SourceTori.{v} C ψ d W P

namespace SourceFactor

attribute [instance] field valuation top localField charZero finiteI group action finiteW

variable (A : SourceFactor.{v,u})

abbrev space := sourceSupported A.C A.hα A.ψ A.s
abbrev Test := ↥A.space
abbrev T := TranslatedUnipotent.ofBasis A.meas A.H A.hα A.b A.induced
abbrev K := (A.C.zeroTests A.T).comap A.space.subtype
abbrev D := (A.C.doubleZeroTests A.T).comap A.space.subtype
abbrev par := sourceParabolic A.C A.hα A.ψ A.s A.P
abbrev Height := SourceFreeHeight A.C
abbrev cut (a : A.Height) := A.tori.supportCut A.hα A.s a
abbrev window (a : A.Height) := sourcePart A.C A.hα A.ψ A.s a A.s

theorem sub : A.D ≤ A.K := Submodule.comap_mono (A.C.doubleZeroTests_le A.T)

/-- The geometric condition on the part outside `P`, at each free height. -/
def Remainder (U : Submodule ℂ ↥A.C.compactTests) : Prop :=
  ∀ a, sourceWindow A.C A.hα a A.ψ (A.s \ A.P) ≤ U

variable {A}

theorem Remainder.cover {U : Submodule ℂ ↥A.C.compactTests} (h : A.Remainder U) (a : A.Height) :
    ComponentCover (E := A.Test) (U.comap A.space.subtype) (A.window a) A.par :=
  A.tori.partCover A.hα A.s a (Set.Subset.refl A.s) (h a)

variable (A)

theorem single (laws : DescentLaws.{0}) (ht : SourceInducedRows laws A.T)
    (hd : SourceParabolicDensity A.C A.hα A.ψ A.P) : A.Remainder (A.C.zeroTests A.T) :=
  fun _ => sourceRemainder_zero A.C A.hα A.H laws A.T ht hd

/-- A compatible orbital expansion on a selected component, for every height. -/
def Expansion (i : A.Idx) : Prop :=
  ∀ a, OrbitalSpectrum (E := ↥A.C.compactTests) (A.C.doubleZeroTests A.T)
    (sourceWindow A.C A.hα a A.ψ {i})
    (sourceFreeTransform A.C A.hα a (offComponents A.ψ {i}) (A.ψ i))

variable {A}

theorem Expansion.auxiliary {i : A.Idx} (h : A.Expansion i) (hs : A.s ⊆ A.P) :
    A.Remainder (A.C.doubleZeroTests A.T) :=
  fun a => sourceRemainder_aux A.C A.hα hs (h a)

theorem Expansion.restrict {i : A.Idx} (h : A.Expansion i) (hi : i ∈ A.s) (a : A.Height) :
    OrbitalSpectrum (E := A.Test) A.D (sourcePart A.C A.hα A.ψ A.s a {i})
      ((sourceFreeTransform A.C A.hα a (offComponents A.ψ {i}) (A.ψ i)).comp
        (sourcePartEquiv A.C A.hα A.ψ A.s a (Set.singleton_subset_iff.mpr hi)).toLinearMap) := by
  let e := sourcePartEquiv A.C A.hα A.ψ A.s a (Set.singleton_subset_iff.mpr hi)
  exact (h a).pullback e.toLinearMap e.surjective (fun _ hx => hx)

variable (A)

/-- A level unit inside the allowed local space. -/
def levelUnit (K₀ : OpenSubgroup (rationalPoints A.X.G))
    (hk : IsCompact (K₀ : Set (rationalPoints A.X.G)))
    (dz : Measure A.C.Z) [dz.IsHaarMeasure]
    (ho : ∀ i ∉ A.s, ∀ y, A.ψ i y ∈ sourceLevelKernel.{v} A.C K₀) : A.Test :=
  ⟨sourceLevelUnit A.C K₀ hk dz, (sourceLevelUnit_mem A.C A.hα K₀ hk A.ψ dz ho).2⟩

/-- Additional data for the stable version of a finite factor. -/
structure Stable where
  R : StableSource A.X
  t : Set A.Idx
  spectrum : SourceCentralSpectrum A.C A.hα R A.ψ t

variable {A} (B : A.Stable)

abbrev Stable.rows (a : A.Height) := sourcePartRow A.C A.hα A.H B.R A.ψ A.s a

theorem Stable.fixed (a : A.Height) (p : SourceFibreIndex A.C a) (r : (B.R.classes p.val).reps)
    (f : A.Test) : B.rows a p r (A.cut a f) = B.rows a p r f :=
  A.tori.supportCut_row A.hα A.H A.s a p r f

theorem Stable.cover {U : Submodule ℂ ↥A.C.compactTests} (h : A.Remainder U) (a : A.Height) :
    ComponentCover (E := A.Test) (U.comap A.space.subtype)
      (MinimalProducts.nullPiece (E := A.Test) (A.window a)
        (Set.range fun p => ∑ r, B.rows a p r)) A.par :=
  A.tori.centralNullCover A.H B.spectrum A.s a (h a)

end SourceFactor
end Langlands.Stabilization.Ordinary.Spectral
