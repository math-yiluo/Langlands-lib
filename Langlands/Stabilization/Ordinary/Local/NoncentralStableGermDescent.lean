import Langlands.Stabilization.Ordinary.Local.EllipticGermDescent
import Langlands.Stabilization.Ordinary.Local.StableSliceTransport

/-! # Stable weighted orbital germ descent at an elliptic Levi element -/

noncomputable section
open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local
open scoped Classical CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M Y R : SourceSpace F}
    {L : SourceLevi X M} {N : SourceLevi Y R} {t : LocalTriplet X} {v : LocalTriplet Y}
    {S : StableInputs t L} {C : StableInputs v N} {D : GermCentre M} {U : GermCentre X}
    {A : GermCentre R} {B : GermCentre Y}

/-- Put the fixed Levi centre in common torus coordinates. -/
structure GermCenterChart (S : StableInputs t L) (T : Type) [CommGroup T] where
  z : parameterCenter S.D →* T
  inj : Function.Injective z

namespace GermCenterChart
variable {T : Type} [CommGroup T] (P : GermCenterChart S T)

/-- The ambient centre in the same coordinates. -/
def ambient : Subgroup T :=
  (((parameterCenter S.E.G).comap S.E.placement.identify.toMonoidHom).subgroupOf
    (parameterCenter S.D)).map P.z

end GermCenterChart

/-- Stable slices at the two levels, together with the dual inclusions for
III.4.3. Only equality of the ambient split components calls for a finite
ambient centre index. -/
structure StableGermSlice (S : StableInputs t L) (C : StableInputs v N)
    (D : GermCentre M) (U : GermCentre X) (A : GermCentre R) (B : GermCentre Y) where
  P : StableCentralizerSlice D A S.levi C.levi
  Q : StableCentralizerSlice U B S.ambient C.ambient
  compatible : ∀ x, L.L.chart.j (P.S.slice.embed x) = Q.S.slice.embed (N.L.chart.j x)
  elliptic : ∃ a b, P.S.SameSplit a b
  a : TwistedSplitComponent X.α
  b : TwistedSplitComponent Y.α
  r : M.tests.Q →ₗ[ℂ] R.tests.Q
  c : X.tests.Q →ₗ[ℂ] Y.tests.Q
  input : P.Realizes r
  output : Q.Realizes c
  maps : ∀ᶠ x in A.near (stableEquisingularSupport N C.levi), r.dualMap x ∈ equisingularSupport L
  T : Type
  [comm : CommGroup T]
  Z : GermCenterChart S T
  H : GermCenterChart C T
  incl : Z.z.range ≤ H.z.range
  finite : centerIndex Z.z.range H.z.range ≠ 0
  centers : Q.S.SameSplit a b → Z.ambient ≤ H.ambient ∧
    Z.z.range ⊔ H.ambient = H.z.range ∧ centerIndex Z.ambient H.ambient ≠ 0

attribute [instance] StableGermSlice.comm

namespace StableGermSlice
variable (W : StableGermSlice S C D U A B)

abbrev near (_W : StableGermSlice S C D U A B) := A.near (stableEquisingularSupport N C.levi)

abbrev same := W.Q.S.SameSplit W.a W.b

/-- The map of fixed centre quotients in III.4.3 in the equal split case. -/
abbrev projection := centerQuotientMap W.Z.z.range W.H.z.range W.Z.ambient W.H.ambient

/-- The coefficient seen by the transfer calculation. -/
def ratio : ℂ := endoscopicFactor True (centerIndex W.Z.z.range W.H.z.range)
  (centerIndex W.Z.ambient W.H.ambient)

/-- Complete the sum over the nonidentity parameters by inserting the
centralizer term with the ratio of indices. -/
def rows (h : ∀ j, Dist M.tests →ₗ[ℂ] Dist (S.E.target j).Y.tests)
    (q : Dist R.tests →ₗ[ℂ] Dist Y.tests) (x : Dist R.tests) : Option S.E.K → Dist X.tests
  | none => if W.same then W.ratio • W.c.dualMap (q x) else 0
  | some j => (S.E.entry j).transfer.dualMap (h j (W.r.dualMap x))

def weight (S : StableInputs t L) : Option S.E.K → ℂ
  | none => 1
  | some j => endoscopicFactor (S.E.entry j).datum.IsElliptic 1 (matrixCenterIndex (S.E.entry j).datum)

end StableGermSlice
end

/-- The missing identity term in III.8.6, with transport to the stable
semisimple fibre and the kernel normalization of III.4.4. -/
def NoncentralStableGermDescent : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M Y R : SourceSpace F}
    {L : SourceLevi X M} {N : SourceLevi Y R} {t : LocalTriplet X} {v : LocalTriplet Y}
    {S : StableInputs t L} {C : StableInputs v N} {D : GermCentre M} {U : GermCentre X}
    {A : GermCentre R} {B : GermCentre Y} (W : StableGermSlice S C D U A B) (Z : LocalSystemB X)
    (K : ∀ k : (S.invariant Z).Λ, InvariantInputs ((S.invariant Z).levis k).upper)
    (u : ∀ k : (S.invariant Z).Λ, Dist M.tests →ₗ[ℂ] sourceGeom ((S.invariant Z).levis k).Y)
    (g : Dist M.tests →ₗ[ℂ] Dist X.tests)
    (h : ∀ j, Dist M.tests →ₗ[ℂ] Dist (S.E.target j).Y.tests)
    (q : Dist R.tests →ₗ[ℂ] Dist Y.tests)
    (E : EllipticGermDescent (S.invariant Z) D U W.near W.r.dualMap
      (StableGermSlice.weight S) (W.rows h q)),
    (E.same ↔ W.same) → E.Reduction → (∀ y k, (E.W y).Proper k (K k) (u k)) →
    RawOrbitalExpansion (S.invariant Z) D K u U g →
    (W.same → ∀ᶠ x in W.near, q x ∈ stableSourceOver Y C.ambient (B.param.fibre B.c)) →
    let l := D.near (stableEquisingularSupport L S.levi)
    Tendsto W.r.dualMap W.near l ∧
    (W.same → Function.Surjective W.projection ∧ W.ratio = (Nat.card W.projection.ker : ℂ)⁻¹) ∧
    ∀ s : Dist M.tests → Dist X.tests, s =ᶠ[l] ⇑(stableWeighted (fun j => (S.E.entry j).entry) g h) →
      ∀ᶠ x in W.near, s (W.r.dualMap x) ∈ stableSourceOver X S.ambient (U.param.fibre U.c) ∧
        s (W.r.dualMap x) = if W.same then
          (Nat.card W.projection.ker : ℂ)⁻¹ • W.c.dualMap (q x) else 0

end Langlands.Stabilization.Ordinary.Local
