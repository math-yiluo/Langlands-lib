import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCompactTest
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzNormOne
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzQuotientExpansion
import Langlands.TraceFormula.CompactCentralizerMeasures
import Langlands.Global.AdelicGroupPolish

/-! # Geometric measures for compact tests on the Harris quotient -/

noncomputable section

set_option autoImplicit false

open NumberField MeasureTheory
open Langlands.Global Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
    (σ : AlgebraInvolution ℚ A)

local notation "H" => QuotientPoints σ
local notation "Λ" => rationalSubgroup σ

/-- A compactly supported test representing the prescribed function on rational
orbits supplies a geometric package on a compact rational quotient. -/
def GeometricSide.ofCompactQuotientTest [T2Space H] [LocallyCompactSpace H] [PolishSpace H]
    [DiscreteTopology Λ] [CompactSpace (LeftQuotient Λ)]
    (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    {fInf : σ.Points ℝ → ℂ} {φ : σ.FiniteAdelicPoints → ℂ}
    (F : C_c(H, ℂ))
    (hF : ∀ γ : σ.similitudes, ∀ g : H, let x := g⁻¹ * rationalPoint σ γ * g
      F x = orbitTest σ fInf φ γ x) :
    GeometricSide σ μH fInf φ := by
  classical
  have hex : ∃ S : GeometricSide σ μH fInf φ, ∀ i, S.rationalQuotientMeasure i Set.univ = 1 := by
    obtain ⟨m, r, hr, _, hcover⟩ :=
      exists_finite_rationalOrbitRepresentatives Λ F F.hasCompactSupport
    have hpre (i : Fin m) : ∃ γ : σ.similitudes, rationalPoint σ γ = (r i : H) :=
      (r i).property
    choose b hb using hpre
    have hdata (i : Fin m) :
        ∃ d : TwistedGeometricMeasures Λ (MonoidHom.id H) (rationalPoint σ (b i)) μH,
          d.rational Set.univ = 1 := by
      apply exists_unitCovolume_geometricMeasures μH Λ
      rw [hb i]
      exact compactSpace_rationalCentralizer_of_compact Λ (r i)
    choose d hd using hdata
    refine ⟨{
      count := m
      rep := b
      distinct := ?_
      covers := ?_
      centralizerMeasure := fun i => (d i).centralizer
      rightInvariant := fun i => (d i).rightInvariant
      finiteOnCompacts := fun i => (d i).finiteOnCompacts
      openPos := fun i => (d i).openPos
      quotientMeasure := fun i => (d i).orbital
      rationalQuotientMeasure := fun i => (d i).rational
      compatible := fun i => (d i).orbital_compatible
      rationalCompatible := fun i => (d i).rational_compatible }, hd⟩
    · intro i j hij
      apply hr i j
      rw [← hb i, ← hb j]
      exact (isTwistedConjugate_rationalPoint_iff σ _ _).mpr hij
    · rintro γ ⟨g, hg⟩
      let a : Λ := ⟨rationalPoint σ γ, _, rfl⟩
      obtain ⟨i, hi⟩ := hcover a ⟨g, (hF γ g).symm ▸ hg⟩
      refine ⟨i, (isTwistedConjugate_rationalPoint_iff σ _ _).mp ?_⟩
      rw [hb i]
      exact hi
  exact hex.choose

end Langlands.Shimura.KottwitzGlobal

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

set_option hygiene false in
local notation "σ" => D.rationalInvolution
set_option hygiene false in
local notation "H" => QuotientPoints D.rationalInvolution
set_option hygiene false in
local notation "Λ" => rationalSubgroup D.rationalInvolution
set_option hygiene false in
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints

/-- The real test and finite Hecke coefficient function give a geometric package
for the supplied product Haar measure on the Harris division-algebra quotient. -/
def kottwitzGeometricSide (hD : D.IsDivision) (hG : IsConnectedReductive D.rationalGroupScheme)
    {χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ} (fInf : TestFunction σ χ)
    {R : Type*} [CommRing R] (ι : R →+* ℂ) (J : CompactOpenLevel Gf)
    (w : Gf ⧸ J.subgroup →₀ R)
    {μ₁ : Measure (normOne σ)} {μH : Measure H}
    (hμ : IsProductHaar σ μ₁ J.subgroup μH) :
    GeometricSide σ μH fInf.toFun (fun y => ι (w y)) := by
  let e := (D.kottwitzNormOneEquiv hD hG).toHomeomorph
  let : T2Space H := e.symm.isEmbedding.t2Space
  let : LocallyCompactSpace H := e.locallyCompactSpace_iff.mp inferInstance
  let : SecondCountableTopology H := e.symm.secondCountableTopology
  let : PolishSpace H := locallyCompactGroup_polishSpace H
  let : DiscreteTopology Λ := D.kottwitzRationalSubgroup_discrete hD hG
  let : CompactSpace (LeftQuotient Λ) := D.kottwitzQuotient_compact hD hG
  let : μH.IsHaarMeasure := hμ.isHaarMeasure
  let : μH.IsMulRightInvariant := hμ.isMulRightInvariant
  exact GeometricSide.ofCompactQuotientTest σ μH
    (compactQuotientTest σ χ J.subgroup ι J.openSubgroup.isOpen J.isCompact fInf w)
    (compactQuotientTest_eq_orbitTest σ χ J.subgroup ι J.openSubgroup.isOpen J.isCompact fInf w)

end Langlands.Shimura.CentralSimpleUnitaryData
