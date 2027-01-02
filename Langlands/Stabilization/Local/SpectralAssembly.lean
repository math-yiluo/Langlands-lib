import Langlands.Stabilization.Local.SpectralPullback
import Langlands.Stabilization.Local.ProperBlocks

/-! # Assembling the ambient and proper Levi spectra of X.3.3 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexConjugate

namespace Langlands.Stabilization.Local.SpectralAssembly
open GroupScheme Endoscopy.SimultaneousTransfer Spectral Weighted WeightedPadic
open EllipticMatrix EllipticPairing TwistInterpolation Elimination SpectralPullback
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F} {t : LocalTriplet G}
  {S : Family t} {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {e : HeightImage G.α ≃+ Λ}

/-- A finite part of the two spectra, before transferring individual traces. -/
structure Part (G : SourceSpace F) (Λ : AddSubgroup E) where
  K : Type
  H : Type
  [fk : Fintype K]
  [fh : Fintype H]
  D : K → Discrete.{u} G
  Y : H → SpectralPullback.Target G Λ

attribute [instance] Part.fk Part.fh

namespace Part
variable (e : HeightImage G.α ≃+ Λ) (laws : DescentLaws.{0}) (C : SplitCentreAction G.α)
  (σ : Measure (RealTorus Λ)) (P : Part.{u} G Λ)

def resolves {J : Type} [Fintype J] (V : J → RealTorus Λ → Test G → ℂ) (key : J → Λ) :
    Prop := (∀ k, (P.D k).resolves e V key) ∧ (∀ d, (P.Y d).resolves laws V key)

def source (f g : Test G) : ℂ := ∫ s, ordinary e P.D f g s ∂σ

def target (f g : Test G) : ℂ := ∫ s, transferred laws C P.Y f g s ∂σ

end Part

variable {D : TraceOrbits.{u,0} e} (A : Selection D)

def properTrace (x : Index A) (s : RealTorus Λ) (f : Test G) : ℂ :=
  ProperBlocks.leviTrace A f x s

def label (x : Index A) : Λ :=
  e ((twistedHeight G.α).height (D.source x.1.val).Q.L.z)

variable (e : HeightImage G.α ≃+ Λ) (C : SplitCentreAction G.α) (σ : Measure (RealTorus Λ))
  {I : Type} (B : I → Block.{u} S) (W : I → Part.{u} G Λ)

def replace (c : ∀ i, (B i).J → (B i).J → ℂ) (i : I) : Block.{u} S :=
  { B i with a := c i }

def locallyFinite (laws : DescentLaws.{0}) : Prop :=
  ∀ f g, (Function.support fun i => (W i).source e σ f g).Finite ∧
    (Function.support fun i => (W i).target laws C σ f g).Finite

def source (P : Part.{u} G Λ) (f g : Test G) : ℂ :=
  P.source e σ f g + ∑' i, (W i).source e σ f g

def target (laws : DescentLaws.{0}) (P : Part.{u} G Λ) (f g : Test G) : ℂ :=
  P.target laws C σ f g + ∑' i, (W i).target laws C σ f g

def Statement : Prop :=
  SpectralPullback.Statement.{u} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : SourceSpace F} {t : LocalTriplet G}
    {S : Family t} {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (e : HeightImage G.α ≃+ Λ) (C : SplitCentreAction G.α) (σ : Measure (RealTorus Λ))
    [IsFiniteMeasure σ] {I : Type} (B : I → Block.{u} S) (W : I → Part.{u} G Λ),
    FullLattice Λ → locallyFinite e C σ W S.laws →
    (∀ i, (W i).resolves e S.laws (tr e (B i)) (fun _ => 0)) →
    ∃ c : ∀ i, (B i).J → (B i).J → ℂ,
      (∀ i f g, AmbientBlocks.term e σ (replace B c i) f g =
        (W i).source e σ f g - (W i).target S.laws C σ f g) ∧
      (∀ f g, (Function.support fun i => AmbientBlocks.term e σ (replace B c i) f g).Finite) ∧
      ∀ {D : TraceOrbits.{u,0} e} (A : Selection D) (P : Part.{u} G Λ),
        P.resolves e S.laws (properTrace A) (label A) →
        ∃ a : Index A → Index A → ℂ, ProperBlocks.aligned A a ∧
          ∀ f g, source e σ W P f g - target C σ W S.laws P f g =
            ProperBlocks.pairing A σ a f g + AmbientBlocks.total e σ (replace B c) f g

#check Part.resolves
#check source
#check target
#check Statement

end Langlands.Stabilization.Local.SpectralAssembly
