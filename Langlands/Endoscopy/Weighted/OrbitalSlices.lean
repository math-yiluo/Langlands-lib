import Langlands.Analysis.Local.QuotientOrbitalInStages
import Langlands.Endoscopy.Weighted.EquisingularSlices

/-! # Equisingular orbital integrals in stages -/

noncomputable section
open Filter Topology MeasureTheory Langlands.HarmonicAnalysis Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.LocalField

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v s e t l

/-- Removing the fixed space in the Levi leaves the entire transverse block. -/
def RelativeDiscriminantStatement : Prop :=
  ∀ (F : Type t) [Field F] (L N : Type l) [AddCommGroup L] [Module F L]
    [FiniteDimensional F L] [AddCommGroup N] [Module F N] [FiniteDimensional F N]
    (α : L ≃ₗ[F] L) (β : N ≃ₗ[F] N), (1 - β.toLinearMap).det ≠ 0 →
    twistedDiscriminant F (α.prodCongr β) =
      twistedDiscriminant F α * (1 - β.toLinearMap).det

variable {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}
  {R : Ordinary A} {O : OrbitalSpace A p}

namespace LeviSlices
variable (D : LeviSlices.{u,v,s,e} R O)

/-- One and the same Haar measure on the centralizing subgroup, in the
ambient group and in the Levi. -/
structure OrbitMeasures where
  Z : Subgroup R.G
  closed : IsClosed (Z : Set R.G)
  sub : Z ≤ D.M
  [measG : MeasurableSpace (LeftQuotient Z)]
  [borelG : BorelSpace (LeftQuotient Z)]
  [measM : MeasurableSpace (LeftQuotient (Z.subgroupOf D.M))]
  [borelM : BorelSpace (LeftQuotient (Z.subgroupOf D.M))]
  dz : Measure Z
  dzM : Measure (Z.subgroupOf D.M)
  [right : dz.IsMulRightInvariant]
  [rightM : dzM.IsMulRightInvariant]
  haar : dz.IsHaarMeasure
  haarM : dzM.IsHaarMeasure
  same : Measure.map (Langlands.HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv sub)
    dzM = dz
  νG : Measure (LeftQuotient Z)
  νM : Measure (LeftQuotient (Z.subgroupOf D.M))
  ambient : IsCompatible Z R.measure.μ dz νG
  levi : IsCompatible (Z.subgroupOf D.M) D.dm dzM νM

attribute [instance] OrbitMeasures.measG OrbitMeasures.borelG OrbitMeasures.measM
  OrbitMeasures.borelM OrbitMeasures.right OrbitMeasures.rightM

/-- The Levi orbital integral uses the inverse action in the presentation
of the Levi space, since the conjugation convention is right conjugation. -/
def leviOrbit (H : D.OrbitMeasures) (x : O.X) (f : SchwartzBruhat O.X)
    (q : LeftQuotient (H.Z.subgroupOf D.M)) : ℂ :=
  f ((D.groupEquiv.symm q.out)⁻¹ • x) * (D.ω q.out.val : ℂ)

/-- Matching orbital formulas in the two groups. The two actions in the
linear discriminants are for the semisimple part. -/
def Orbital (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Δ : Y → F) (y : Y) (τ : Dist A) : Prop :=
  ∃ (x : O.X) (_ : O.π x = y) (H : D.OrbitMeasures)
    (hZ : H.Z ≤ R.space.centralizer (D.incl x)) (hω : ∀ z : H.Z, D.ω z = 1)
    (L N : Type l) (_ : AddCommGroup L) (_ : Module F L) (_ : FiniteDimensional F L)
    (_ : AddCommGroup N) (_ : Module F N) (_ : FiniteDimensional F N)
    (α : L ≃ₗ[F] L) (β : N ≃ₗ[F] N),
    (1 - β.toLinearMap).det = Δ y ∧
    (∀ f, Integrable (D.leviOrbit H x f) H.νM ∧
      τ (O.test f) = (twistedDiscriminantFactor F α : ℂ) * ∫ q, D.leviOrbit H x f q ∂H.νM) ∧
    let φ := twistedIntegrand R.space (D.incl x) H.Z hZ D.ω hω
      (R.coset.indicator fun _ => 1) (fun g => twistedWeight D.Φ D.a (D.height g))
      (fun z g => by simpa using D.invariant ⟨z.val, H.sub z.property⟩ g 1 (one_mem _))
    StronglyMeasurable φ ∧ Integrable φ H.νG ∧
    R.r τ = (twistedDiscriminantFactor F (α.prodCongr β) : ℂ) * ∫ q, φ q ∂H.νG

/-- The incidence relation keeps the conjugating coset, forgetting which
point of the fiber met the unit. -/
def incidence (U : Set Y) : Set (U × LeftQuotient D.M) :=
  {z | ∃ (g : R.G) (x : O.X), leftQuotientMap D.M g = z.2 ∧ O.π x = z.1.val ∧
    R.space.conj g (D.incl x) ∈ R.coset}

/-- Properness over a neighborhood and generation by actual orbital
integrals, before disintegration over the Levi. -/
def OrbitData (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (c : Y) : Prop :=
  T2Space R.G ∧ LocallyCompactSpace R.G ∧ IsClosed (D.M : Set R.G) ∧
  SFinite D.dm ∧ SFinite D.ν ∧
  (∃ U ∈ 𝓝 c, IsProperMap (fun z : D.incidence U => z.val.1)) ∧
  ∃ Δ : Y → F, ContinuousAt Δ c ∧ Δ c ≠ 0 ∧ ∀ᶠ y in 𝓝 c,
    D.ratio y = (Real.sqrt (residueNormalizedAbsoluteValue F (Δ y)) : ℂ) ∧
    geometricAt A (classFilter p y) ≤ Submodule.span ℂ {τ | D.Orbital.{u,v,s,e,t,l} F Δ y τ}

end LeviSlices

/-- Disintegrate the ambient integral and identify the normalized inner integral. -/
def OrbitGeneratorStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y]
    [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (p : A.Index → Y)
    (R : Ordinary A) (O : OrbitalSpace A p) (D : LeviSlices.{u,v,s,e} R O)
    [T2Space R.G] [LocallyCompactSpace R.G] [SFinite D.dm] [SFinite D.ν],
    IsClosed (D.M : Set R.G) → ∀ (Δ : Y → F) (y : Y), Δ y ≠ 0 →
    D.ratio y = (Real.sqrt (residueNormalizedAbsoluteValue F (Δ y)) : ℂ) →
    ∀ τ, D.Orbital.{u,v,s,e,t,l} F Δ y τ → τ ∈ D.generators y

/-- A local family of orbital presentations supplies the slice criterion. -/
def OrbitAtClassStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y]
    [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (p : A.Index → Y)
    (R : Ordinary A) (O : OrbitalSpace A p) (D : LeviSlices.{u,v,s,e} R O)
    (c : Y), D.OrbitData.{u,v,s,e,t,l} F c → D.AtClass c

def OrbitalSlicesStatement : Prop :=
  RelativeDiscriminantStatement.{t,l} ∧ OrbitGeneratorStatement.{u,v,s,e,t,l} ∧
    OrbitAtClassStatement.{u,v,s,e,t,l}

end Langlands.Endoscopy.Weighted.Unramified
