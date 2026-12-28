import Langlands.Stabilization.Geometric.LocalSourceDescent
import Langlands.Stabilization.Geometric.LocalSourceSupport
import Langlands.Stabilization.Geometric.LocalSourceCuspidal
import Langlands.Stabilization.Geometric.LocalTestDomain

/-! # The ordinary and principal local maps on the parabolic null space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {H : SourceHeight M}
  {A : Type*} [AddCommGroup A] [Module ℂ A] {K : Type*}

/-- The two linear maps, one cuspidal and one compact, agree after correction.
The uncorrected map is characterized on common regular rows and computes the
prescribed functional on the entire geometric part of the row dual. -/
structure SourceCentre.Realizes (C : SourceCentre M) (E : H.Evaluations)
    {R : K → SourceSpace F} (D : ∀ k, SourceLevi M (R k)) (L : SourceLevi X M)
    (I : Dist M.tests →ₗ[ℂ] Module.Dual ℂ A) (θ : A →ₗ[ℂ] C.tests)
    (ε : A →ₗ[ℂ] C.cuspidal E D) (κ : A →ₗ[ℂ] C.compactTests) : Prop where
  corrected : ∀ f, (ε f).val + (C.orbitals E).classOf (θ f) =
    (C.orbitals E).classOf (C.includeCompact (κ f))
  regular : ∀ f (u : (C.orbitals E).Q), u = (ε f).val ↔
    ∀ p ∈ L.L.regular, (C.orbitals E).eval p u = I (E.row p) f
  singular : ∀ f (δ : E.dual), δ.val ∈ sourceGeom M →
    Function.HasFiniteSupport (fun y => C.component E δ y (ε f).val) ∧
      C.pairing E δ (ε f).val = I δ.val f

namespace TranslatedUnipotent

variable [CharZero F] {Z J : Type} [Fintype J] (T : TranslatedUnipotent X Z J)
  {t : LocalTriplet X} {L : SourceLevi X M}

/-- Test-independent alternatives for the top ordinary and endoscopic germs.
At a central translate one only compares the coordinates outside `par`. -/
inductive OrdinaryTop (Q : GermPairDomain) (t : LocalTriplet X) (L : SourceLevi X M)
    (D : GermCentre M) (gE g : Dist M.tests →ₗ[ℂ] Dist X.tests) : GermCentre X → Prop where
  | descent (U : GermCentre X) {N : Type} [Fintype N] (a : N → SourceGermDescentTerm Q t L D)
      (endo : ∀ᶠ i in sourceRegularNear L D, gE (M.tests.eval i) =
        ∑ j, (a j).lift i ((a j).hE ((a j).arg i)))
      (inv : ∀ᶠ i in sourceRegularNear L D, g (M.tests.eval i) =
        ∑ j, (a j).lift i ((a j).h ((a j).arg i))) :
      OrdinaryTop Q t L D gE g U
  | central (z : Z)
      (hE : LinearMap.range gE ≤ supportedOn X.tests (T.centre z).index {(T.centre z).c})
      (h : LinearMap.range g ≤ supportedOn X.tests (T.centre z).index {(T.centre z).c})
      (ell : ∀ j ∉ T.par, ∀ᶠ i in sourceRegularNear L D,
        regularCoord (T.supportBasis z) hE i j = regularCoord (T.supportBasis z) h i j) :
      OrdinaryTop Q t L D gE g (T.centre z)

/-- For the principal stable germ the central hypothesis concerns just the
nonstable elliptic coordinates. -/
inductive PrincipalTop (Q : StableGermDomain) (S : StableInputs t L)
    (D : GermCentre M) (g : Dist M.tests →ₗ[ℂ] Dist X.tests) : GermCentre X → Prop where
  | descent (U : GermCentre X) {N : Type} [Fintype N] (a : N → StableSourceDescent Q S D)
      (expansion : ∀ᶠ i in sourceRegularNear L D, g (sourceStableRow S.levi i).val =
        ∑ j, (a j).lift i ((a j).h ((a j).arg i))) :
      PrincipalTop Q S D g U
  | central (z : Z) (h : ∀ x, g x ∈ (T.centre z).distributions)
      (ell : ∀ j ∉ T.par, (T.basis z j).val ∉ stableDual X.tests (sourceRows X S.ambient) →
        ∀ᶠ i in sourceRegularNear L D,
          (T.basis z).repr ⟨g (sourceStableRow S.levi i).val, h _⟩ j = 0) :
      PrincipalTop Q S D g (T.centre z)

variable (q : A →ₗ[ℂ] X.tests.Q)

abbrev ordinaryTest := q.comp (T.zeroSpace q).subtype

abbrev principalTest (R : StableSource X) := q.comp (T.unsZeroSpace q R).subtype

omit [CharZero F] [Fintype J] in
theorem principal_unstable (R : StableSource X) (f : T.unsZeroSpace q R) :
    T.principalTest q R f ∈ stableKernel X.tests (sourceRows X R) := f.property.2

variable (H : SourceHeight M) (C : SourceCentre M) {laws : DescentLaws.{0}}
  {V : Set (HeightImage M.α)}

/-- The local ordinary difference on the parabolic null space, with its
compact modification. The descent family specifies the Levis testing cuspidality. -/
theorem ordinary_map {P : ComparisonDomain} {Q : GermPairDomain}
    (a : ComparisonInputs t L) (D : K → OrdinaryDescent laws P a)
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (dev : OnPriorTriplets (PairedDevelopments P Q) t.kind t.dimSC)
    (ht : ∀ c, Tendsto M.tests.eval (sourceRegularNear L (H.centre c))
      ((H.centre c).near (equisingularSupport L)))
    (data : ∀ c, ∃ (U : GermCentre X) (N : Type) (_ : Fintype N)
      (m : N → GermPairTerm P Q t L (H.centre c)) (gE g : Dist M.tests →ₗ[ℂ] Dist X.tests),
      PairedGermExpansion a U m gE g ∧ T.OrdinaryTop Q t L (H.centre c) gE g U)
    (s : HeightSection (twistedHeight M.α) C.Z V)
    (m : OrdinaryCompactModification L.L.regular (T.zeroSpace q) C.tests
      (fun p => (C.orbitals H.ordinary).orbital p.val))
    (ho : ∀ f p, m.I f p = a.invariant.integral (M.tests.eval p.val) (q f.val))
    (he : ∀ f p, m.IE f p = a.E.integral a.stable (M.tests.eval p.val) (q f.val))
    (bo : SupportedOnCompact C.Z (SourceCentre.locus H L) fun i f => m.Ihat f i)
    (be : SupportedOnCompact C.Z (SourceCentre.locus H L) fun i f => m.IhatE f i)
    (hz : ∀ f : T.zeroSpace q, C.RegularData L.L.regular
      (fun p => weightedDefect a (M.tests.eval p) (q f.val))) :
    ∃ ε κ, C.Realizes H.ordinary (fun k => (D k).levi) L
      ((T.ordinaryTest q).dualMap.comp (weightedDefect a)) m.correction ε κ := by
  have hg := Evaluations.ordinary_germs (H := H) (T.ordinaryTest q) a ih dev ht (by
    intro c
    obtain ⟨U, N, _, m', gE, g, hp, top⟩ := data c
    refine ⟨U, N, inferInstance, m', gE, g, hp, fun f => ?_⟩
    cases top with
    | descent _ b h₁ h₂ => exact .descent b h₁ h₂
    | central z h₁ h₂ h₃ => exact T.ordinaryCentral q z h₁ h₂ h₃ f.property)
  have hb := C.ordinary_bound H L (T.ordinaryTest q) a s m ho he bo be
  obtain ⟨ε, κ, h₁, h₂, h₃⟩ := C.exists_cuspidal H.ordinary (fun k => (D k).levi) L
    _ _ (C.ordinary_compatible H) (Evaluations.ordinary_separates L H) s hg hb hz (by
      intro f k p
      exact LinearMap.congr_fun ((D k).vanish ih p) (q f.val))
  exact ⟨ε, κ, h₁, h₂, h₃⟩

/-- The principal stable map on the unstable part of the parabolic null space. -/
theorem principal_map {P : StabilityDomain} {Q : StableGermDomain}
    (S : StableInputs t L) (B : LocalSystemB X) (D : K → PrincipalDescent laws P S B)
    (ih : LocalInductionHypotheses (StabilityAssertion P) t L)
    (dev : OnPriorTriplets (StableDevelopments P Q) t.kind t.dimSC)
    (ht : ∀ c, Tendsto M.tests.eval (sourceRegularNear L (H.centre c))
      ((H.centre c).near (equisingularSupport L)))
    (data : ∀ c, ∃ (U : GermCentre X) (N : Type) (_ : Fintype N)
      (m : N → StableGermTerm P Q S (H.centre c)) (g : Dist M.tests →ₗ[ℂ] Dist X.tests),
      PrincipalExpansion S B (H.centre c) U m g ∧ T.PrincipalTop Q S (H.centre c) g U)
    (s : HeightSection (twistedHeight M.α) C.Z V)
    (m : StableCompactModification L.L.regular (T.unsZeroSpace q S.ambient) C.tests
      (fun p => (C.orbitals (H.stable S.levi)).orbital p.val))
    (hr : ∀ f p, m.Sr f p =
      S.integral B (stableRow M.tests (sourceRows M S.levi) p.val) (q f.val))
    (hs : ∀ f, q f.val ∈ stableKernel X.tests (sourceRows X S.ambient) → m.stab f = 0)
    (hb : SupportedOnCompact C.Z (SourceCentre.locus H L) fun i f => m.Shat f i)
    (hz : ∀ f : T.unsZeroSpace q S.ambient, C.RegularData L.L.regular
      (fun p => S.integral B (stableRow M.tests (sourceRows M S.levi) p) (q f.val))) :
    ∃ ε κ, C.Realizes (H.stable S.levi) (fun k => (D k).levi) L
      ((T.principalTest q S.ambient).dualMap.comp (S.integral B)) m.θM ε κ := by
  have hu := T.principal_unstable q S.ambient
  have hg := Evaluations.stable_germs (H := H) (T.principalTest q S.ambient) S B ih dev ht hu (by
    intro c
    obtain ⟨U, N, _, m', g, hp, top⟩ := data c
    refine ⟨U, N, inferInstance, m', g, hp, fun f => ?_⟩
    cases top with
    | descent _ b h₁ => exact .descent b h₁
    | central z h₁ h₂ => exact (T.stableCentral (Q := Q) (S := S) q z h₁ h₂ f.property).1)
  have bound := C.principal_bound H L (T.principalTest q S.ambient) S B s m hr hu hs hb
  obtain ⟨ε, κ, h₁, h₂, h₃⟩ := C.exists_cuspidal (H.stable S.levi) (fun k => (D k).levi) L
    _ _ (C.stable_compatible H S.levi) (Evaluations.stable_separates L H S.levi)
    s hg bound hz (fun f k p => (D k).vanish ih p (q f.val) (hu f))
  exact ⟨ε, κ, h₁, h₂, h₃⟩

end TranslatedUnipotent
end Langlands.Stabilization.Geometric
