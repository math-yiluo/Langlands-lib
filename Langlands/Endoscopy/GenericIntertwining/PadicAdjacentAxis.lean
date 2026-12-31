import Langlands.Endoscopy.GenericIntertwining.PadicProductLaws
import Langlands.Endoscopy.GenericIntertwining.NormalizedEntryGallery

/-! # Adjacent chamber conditions for the normalized operators on the imaginary axis -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight ArthurNormalization Aubert.General
open scoped Classical

universe u v g y t w l

/-- Two conditions on ordered pairs of adjacent parabolics. The unnormalized
round trip has the prescribed scalar on a dense open set and the quotient
has a holomorphic representative at each imaginary parameter. -/
def SameLeviFamily.AdjacentNormalization {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {M : Subgroup G} {V : Type y}
    [AddCommGroup V] [Module ℂ V] {ι : Type t} [Fintype ι]
    (K : Subgroup G) (S : Set (LeviParabolic M)) (d : LeviParabolic M → LeviParabolic M → ℕ)
    (σ : (ι → ℂ) → Representation ℂ M V) (I : ∀ z, SameLeviFamily M (σ z))
    (r : (ι → ℂ) → LeviParabolic M → LeviParabolic M → ℂ) : Prop :=
  ∀ P ∈ S, ∀ Q ∈ S, d P Q = 1 →
    (∃ U : Set (ι → ℂ), IsOpen U ∧ Dense U ∧ ∀ z ∈ U,
      ∀ f, I z Q P (I z P Q f) = (r z Q P * r z P Q) • f) ∧
    ∀ z : ι → ℂ, (∀ i, (z i).re = 0) → HasNormalizedEntryAt K σ I r P Q z

/-- For the Arthur normalizing factor on a finite chamber set, the additive
product and diagonal on a dense open set reduce existence and multiplicativity
of regular normalized values to adjacent pairs. -/
def PadicAdjacentAxisStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type y} [AddCommGroup V] [Module ℂ V]
    {ι : Type t} [Fintype ι] {η : Type w} (std : η → Parabolic G) (M : Subgroup G)
    {k : Kind} {n : ℕ} {B : Type l} [Field B]
    (C : Conventions.{u,v} F E) (A : Frame k n B G) (L : Levi k n) (wt : ι → Lattice n)
    (pair : Weight n → Pair.{u,v} F E)
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (K : Subgroup G) (σ : (ι → ℂ) → Representation ℂ M V)
    (I : ∀ z, SameLeviFamily M (σ z)),
    let S := parabolicsWithLevi std M
    let d := chamberDistance std M
    let r := normalizingFactor std M C (frameWeightData A L wt pair cont)
    ChamberDistance S d →
    (∀ β ∈ (coroots k n).image (restrict L), β ≠ 0 → ∃ i, β (wt i) ≠ 0) →
    (∀ P ∈ S, ∀ g : G, ∃ a ∈ P.P, ∃ b ∈ K, g = a * b) →
    (∀ P ∈ S, P.HasFlatExtensions K σ) →
    S.Finite →
    (∃ U : Set (ι → ℂ), IsOpen U ∧ Dense U ∧ ∀ z ∈ U,
      (I z).AdditiveOn S d ∧ ∀ P ∈ S, ∀ f, I z P P f = f) →
    SameLeviFamily.AdjacentNormalization K S d σ I r →
    (∀ z : ι → ℂ, (∀ i, (z i).re = 0) →
      SameLeviFamily.IsNormalizedValue K S σ I r z
        (SameLeviFamily.normalizedValue K S σ I r z)) ∧
    SameLeviFamily.SourceAxisLaws K S σ I r

end Langlands.Endoscopy.GenericIntertwining
