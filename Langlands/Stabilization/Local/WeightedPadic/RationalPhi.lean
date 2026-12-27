import Langlands.Stabilization.Local.WeightedPadic.TemperedOmega
import Langlands.Stabilization.Local.WeightedPadic.PaleyWienerRealization

/-! # Weighted character map on the original rational twisted quotients -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open HarishChandraSchwartz HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r k l

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}

/-- Unlocalized weighted characters, with the twisting parameter in lattice coordinates. -/
abbrev RationalFamily (X M : SourceSpace F) (Λ : AddSubgroup E) :=
  TemperedOmega.{u} M → RealTorus Λ → Distribution (rationalPoints X.G)

/-- Maps on the original almost compact spaces, independent of lattice bases. -/
abbrev PhiMap (X M : SourceSpace F) :=
  (Weighted.twistedHeight X.α).ac →ₗ[ℂ] (Weighted.sourceChart M).almost.Q

variable (L : SourceLevi X M) (e : Weighted.HeightImage M.α ≃+ Λ)
  (σ : Measure (RealTorus Λ)) (J : RationalFamily.{u} X M Λ)

/-- The weighted coefficient indexed by an original Levi height. -/
def rationalCoefficient (τ : TemperedOmega.{u} M) (y : Weighted.HeightImage M.α)
    (f : SchwartzBruhat (rationalPoints X.G)) : ℂ :=
  heightCoefficient σ (fun s => J τ s f) (e y)

/-- Require the trace identity for every representative of the output class. -/
def IsRationalPhi (Φ : PhiMap X M) : Prop :=
  ∀ f φ, (Weighted.sourceChart M).almost.classOf φ = Φ f →
    ∀ τ : TemperedOmega.{u} M, ∀ y : Weighted.HeightImage M.α,
      τ.trace ((Weighted.twistedHeight M.α).slice y φ) =
        rationalCoefficient e σ J τ y
          ((Weighted.twistedHeight X.α).slice (Weighted.leviHeight L.L y) f)

/-- The map on almost compact tests, in the original coordinates. -/
def rationalPhi (h : ∃! Φ, IsRationalPhi L e σ J Φ) : PhiMap X M :=
  h.exists.choose

/-- The map on compact tests with values in the same almost compact quotient. -/
def rationalPhiCompact (h : ∃! Φ, IsRationalPhi L e σ J Φ) :
    SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] (Weighted.sourceChart M).almost.Q :=
  (rationalPhi L e σ J h).comp (Weighted.twistedHeight X.α).includeTest

/-- The compact identity involves the whole ambient test. -/
def IsCompactPhi (Ψ : SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] (Weighted.sourceChart M).almost.Q) :
    Prop :=
  ∀ f φ, (Weighted.sourceChart M).almost.classOf φ = Ψ f →
    ∀ τ y, τ.trace ((Weighted.twistedHeight M.α).slice y φ) = rationalCoefficient e σ J τ y f

/-- Identification of the two transforms and the hypotheses for spectral localization. -/
def SpectralInput {T : Type r} {V : Type k} [AddCommGroup V] [Module ℂ V]
    (P : TemperedModel.{_,_,_,_,_,_,_,l} (latticeOrbits M e) (rationalPoints X.G)
      (TemperedOmega.{u} M) T V) : Prop :=
  (∀ τ s f, P.spectrum.trace τ s ((latticeOrbits M e).compact.classOf f) =
    τ.traceAt e s f) ∧
  P.spectrum.weighted = J ∧ P.Regular ∧ P.FiniteAtLevel ∧ P.PaleyWiener ∧
  ∀ j f, Nonempty ((P.orbit j).DescentSeries (fun x => P.J x f))

/-- The compact formula, level control, the height multiplier, and the comparison
with any compact localization, all on rational points. -/
def RationalPhiLaws (h : ∃! Φ, IsRationalPhi L e σ J Φ) : Prop :=
  let C := Weighted.twistedHeight X.α
  let D := Weighted.twistedHeight M.α
  let O := Weighted.sourceChart M
  let Φ := rationalPhi L e σ J h
  let Ψ := rationalPhiCompact L e σ J h
  IsCompactPhi e σ J Ψ ∧ (∀ Ψ', IsCompactPhi e σ J Ψ' → Ψ' = Ψ) ∧
  (∀ K : CompactOpenSubgroup (rationalPoints X.G), ∃ U : CompactOpenSubgroup (rationalPoints M.G),
    ∀ f : C.ac, IsBiInvariant K.toSubgroup f.val →
      ∃ φ : D.ac, IsBiInvariant U.toSubgroup φ.val ∧ O.almost.classOf φ = Φ f) ∧
  (∀ (f : C.ac) b (f' : C.ac), f'.val = C.cut b f.val →
    ∀ p, O.almost.eval p (Φ f') =
      b (Weighted.leviHeight L.L (O.ht p)) * O.almost.eval p (Φ f)) ∧
  (∀ K : CompactOpenSubgroup (rationalPoints X.G), ∃ U : CompactOpenSubgroup (rationalPoints M.G),
    ∀ f : SchwartzBruhat (rationalPoints X.G), IsBiInvariant K.toSubgroup f →
    ∀ b : Weighted.HeightImage M.α → ℂ, (Function.support b).Finite →
      ∃ φ : SchwartzBruhat (rationalPoints M.G), IsBiInvariant U.toSubgroup φ ∧
        ∀ τ y, τ.trace (D.compactCut (point y) φ) = rationalCoefficient e σ J τ y f * b y) ∧
  (∀ f (b : Weighted.HeightImage M.α → ℂ) φ, (∀ τ y, τ.trace (D.compactCut (point y) φ) =
      rationalCoefficient e σ J τ y f * b y) →
    ∀ p, O.value p φ = b (O.ht p) * O.almost.eval p (Ψ f)) ∧
  (∀ p (b : Weighted.HeightImage M.α → ℂ) (φ : D.ac) (φ' : SchwartzBruhat (rationalPoints M.G)),
    b (O.ht p) = 1 → φ'.val = D.cut b φ.val → O.value p φ' = O.almost.orbital p φ) ∧
  ∀ τ y (b : Weighted.HeightImage X.α → ℂ) (f : C.ac) (f' : SchwartzBruhat (rationalPoints X.G)),
    b (Weighted.leviHeight L.L y) = 1 → f'.val = C.cut b f.val →
      rationalCoefficient e σ J τ y f' =
        rationalCoefficient e σ J τ y (C.slice (Weighted.leviHeight L.L y) f)

/-- Apply spectral realization and ambient equivariance with the Levi origin shift. -/
def RationalPhiStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} (L : SourceLevi X M)
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {B : Type w} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
    (e : Weighted.HeightImage M.α ≃+ Λ) (g : Weighted.HeightImage X.α ≃+ Γ)
    (pull : RealTorus Γ →+ RealTorus Λ)
    (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (J : RationalFamily.{u} X M Λ)
    {T : Type r} {V : Type k} [AddCommGroup V] [Module ℂ V]
    (P : TemperedModel.{_,_,_,_,_,_,_,l} (latticeOrbits M e) (rationalPoints X.G)
      (TemperedOmega.{u} M) T V),
    FullLattice Λ → FullLattice Γ → DualProjection (projectLinear L e g) pull →
    SpectralInput e J P →
    (∀ τ, CentralEquivariant (basedAmbient L g) pull (J τ)) →
    (∀ τ y b f, rationalCoefficient e σ J τ y ((Weighted.twistedHeight X.α).compactCut b f) =
      b (Weighted.leviHeight L.L y) * rationalCoefficient e σ J τ y f) ∧
    (∃! Φ, IsRationalPhi L e σ J Φ) ∧
    ∀ h : ∃! Φ, IsRationalPhi L e σ J Φ, RationalPhiLaws L e σ J h

end Langlands.Stabilization.Local.WeightedPadic
