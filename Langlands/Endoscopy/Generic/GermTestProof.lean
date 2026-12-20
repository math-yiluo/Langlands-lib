import Langlands.Endoscopy.Generic.GermTest
import Langlands.Endoscopy.Tempered.GermDilationProof
import Langlands.Endoscopy.Tempered.OrdinaryCoefficientProof
import Langlands.Endoscopy.Tempered.OrbitalSeparationProof

/-! # Realization of the regular test from two local character germs -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Whittaker

universe g h i j v w o p k l r s

/-- At an isolated Whittaker orbit the regular coefficient of the germ is the
indicator of a nonzero Whittaker model. -/
private theorem coefficient
    {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {ψ : UnitaryAdditiveCharacter F}
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    [μ.Regular] [μ.IsMulRightInvariant]
    {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    {A : GermModel.{g,i,v,o,k} ψ μ π O} {a : O} {U : Subgroup G} {χ : U →* ℂˣ}
    (h : GermModel.AtOrbit.{g,i,v,o,k,r} A a U χ) :
    ∀ i, A.D.coeff i a = indicator (Nontrivial (functionals U χ (π.rep i))) := by
  obtain ⟨reg, lower, lattices, one⟩ := h
  exact ordinaryCoefficient.{g,i,v,0,o,k,0,r} ψ A.symm A.nondeg A.dY μ π A.D A.e a (A.x a)
    U χ A.zero A.one A.germ A.reg A.lower reg lower lattices one

theorem germTest : GermTestStatement.{g,h,i,j,v,w,o,p,k,l,r,s} := by
  intro F _ _ _ _ _ ψ G _ _ _ _ _ _ _ _ _ μ _ _ _ H _ _ _ _ _ _ _ _ ν _ _ _
    I _ J _ π σ M U χ O _ P _ U' χ' D
  obtain ⟨C, hC, small, expands⟩ := germDilation.{g,i,v,0,o,k,0} ψ D.A.symm D.A.nondeg
    D.A.dY μ π D.A.D D.A.e D.t D.A.zero D.A.one D.tendsto D.A.reg D.A.lower D.A.germ
  obtain ⟨C', hC', small', expands'⟩ := germDilation.{h,j,w,0,p,l,0} ψ D.B.symm D.B.nondeg
    D.B.dY ν σ D.B.D D.B.e D.t D.B.zero D.B.one D.tendsto D.B.reg D.B.lower D.B.germ
  refine ⟨C, C', ⟨hC, small⟩, ⟨hC', small'⟩, expands, expands', ?_,
    coefficient D.source, fun a => coefficient (D.target a)⟩
  obtain ⟨csmul, meas, opens, orbitμ, finite, disjoint, nz, integral⟩ := D.orbital
  exact orbitalSeparation ψ D.A.symm D.A.nondeg D.A.dY G D.A.x orbitμ
    D.A.D.regular disjoint nz integral

end Langlands.Endoscopy.Generic
