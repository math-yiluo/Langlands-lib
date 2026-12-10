import Langlands.Shimura.PEL.HarrisKottwitzSplitHaar
import Langlands.Shimura.PEL.HarrisKottwitzProductOrbit

/-! # Three-place factorization of a Harris geometric term -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.KottwitzReal Langlands.Shimura.KottwitzUnramified

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace finiteAdelicMeasurableSpace finiteAdelicBorelSpace
  localPointsMeasurableSpace localPointsBorelSpace primeToPointsMeasurableSpace primeToPointsBorelSpace

private abbrev ordinaryCentralizer {G : Type} [Group G] (x : G) :=
  twistedCentralizer (MonoidHom.id G) x

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  {σ : AlgebraInvolution ℚ A} (p : ℕ) [Fact p.Prime] (γ : σ.similitudes)

local notation "G₁" => normOne σ
local notation "Gf" => σ.FiniteAdelicPoints
local notation "Gp" => σ.Points (FiniteCompletion ℚ (rationalPrimePlace p))
local notation "Gaway" => σ.PrimeToPoints p
local notation "H" => QuotientPoints σ
local notation "γ₁" => normalized σ (σ.diagonalPoints ℝ γ)
local notation "γf" => σ.finiteAdelicDiagonal γ
local notation "γp" => (localSplit p σ γf).1
local notation "γaway" => (localSplit p σ γf).2
local notation "C₁" => ordinaryCentralizer γ₁
local notation "Cf" => ordinaryCentralizer γf
local notation "Cp" => ordinaryCentralizer γp
local notation "Caway" => ordinaryCentralizer γaway

/-- A compatible geometric term with the product centralizer normalization is
the rational covolume times the real, local and away orbital integrals. -/
abbrev RegularGeometricOrbitalFactorizationStatement : Prop :=
  ∀ [SecondCountableTopology Gf] (m₁ : Measure G₁) (mp : Measure Gp) (maway : Measure Gaway)
    [IsFiniteMeasureOnCompacts m₁] [IsFiniteMeasureOnCompacts mp]
    [IsFiniteMeasureOnCompacts maway]
    (μ₁ : Measure C₁) (μp : Measure Cp) (μaway : Measure Caway)
    [μ₁.IsMulRightInvariant] [μp.IsMulRightInvariant] [μaway.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μ₁] [IsFiniteMeasureOnCompacts μp]
    [IsFiniteMeasureOnCompacts μaway]
    (ν₁ : Measure (LeftQuotient C₁)) (νp : Measure (LeftQuotient Cp))
    (νaway : Measure (LeftQuotient Caway)),
    IsCompatible C₁ m₁ μ₁ ν₁ → IsCompatible Cp mp μp νp →
    IsCompatible Caway maway μaway νaway →
    ∀ (d : TwistedGeometricMeasures (rationalSubgroup σ) (MonoidHom.id H) (rationalPoint σ γ)
        (realFiniteAmbientMeasure m₁ (splitFiniteAmbientMeasure p mp maway))),
    d.centralizer = realFiniteCentralizerMeasure γ μ₁
      (splitFiniteCentralizerMeasure p γf μp μaway) →
    ∀ (fInf : σ.Points ℝ → ℂ) (fp : Gp → ℂ) (faway : Gaway → ℂ),
    d.term (orbitTest σ fInf (fun x => fp (localSplit p σ x).1 * faway (localSplit p σ x).2) γ) =
      ((d.rational Set.univ).toReal : ℂ) *
        (orbitalIntegral γ₁ ν₁ (fun x => fInf
          (scalarPoint σ (scale σ (σ.diagonalPoints ℝ γ)) * x.val)) *
          orbitalIntegral γp νp fp * orbitalIntegral γaway νaway faway)

set_option maxHeartbeats 1400000 in
theorem regularGeometricOrbitalFactorization :
    RegularGeometricOrbitalFactorizationStatement p γ := by
  intro _ m₁ mp maway _ _ _ μ₁ μp μaway _ _ _ _ _ _ ν₁ νp νaway h₁ hp haway d hd fInf fp faway
  let e := localSplit p σ
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : T2Space H := inferInstanceAs (T2Space (G₁ × Gf))
  let : LocallyCompactSpace H := inferInstanceAs (LocallyCompactSpace (G₁ × Gf))
  let : SecondCountableTopology Gp :=
    (e.symm.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkLeft (1 : Gaway))).secondCountableTopology
  let : SecondCountableTopology Gaway :=
    (e.symm.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkRight (1 : Gp))).secondCountableTopology
  let : T2Space Gp := σ.points_t2Space _
  let : T2Space (PrimeToFiniteAdeles p) := t2Space_primeToFiniteAdeles p
  let : T2Space Gaway := σ.points_t2Space _
  let : LocallyCompactSpace (Gp × Gaway) :=
    e.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : LocallyCompactSpace Gp := (isOpenQuotientMap_fst (Y := Gaway)).locallyCompactSpace
  let : LocallyCompactSpace Gaway := (isOpenQuotientMap_snd (X := Gp)).locallyCompactSpace
  let : LocallyCompactSpace C₁ := (isClosed_twistedCentralizer_id γ₁).locallyCompactSpace
  let : LocallyCompactSpace Cp := (isClosed_twistedCentralizer_id γp).locallyCompactSpace
  let : LocallyCompactSpace Caway := (isClosed_twistedCentralizer_id γaway).locallyCompactSpace
  let : LocallyCompactSpace Cf := (isClosed_twistedCentralizer_id γf).locallyCompactSpace
  let : SecondCountableTopology C₁ := TopologicalSpace.Subtype.secondCountableTopology (C₁ : Set G₁)
  let : SecondCountableTopology Cp := TopologicalSpace.Subtype.secondCountableTopology (Cp : Set Gp)
  let : SecondCountableTopology Caway :=
    TopologicalSpace.Subtype.secondCountableTopology (Caway : Set Gaway)
  let : SecondCountableTopology Cf := TopologicalSpace.Subtype.secondCountableTopology (Cf : Set Gf)
  let : SigmaFinite μ₁ := sigmaFinite_of_locallyFinite
  let : SigmaFinite μp := sigmaFinite_of_locallyFinite
  let : SigmaFinite μaway := sigmaFinite_of_locallyFinite
  let mf := splitFiniteAmbientMeasure p mp maway
  let μf := splitFiniteCentralizerMeasure p γf μp μaway
  let νf := splitFiniteOrbitalMeasure p γf νp νaway
  let : IsFiniteMeasureOnCompacts mf :=
    IsFiniteMeasureOnCompacts.map (mp.prod maway) e.symm.toHomeomorph
  let : IsFiniteMeasureOnCompacts μf := by
    change IsFiniteMeasureOnCompacts
      (twistedCentralizerProductMeasure e.symm (MonoidHom.id _) (MonoidHom.id _) (MonoidHom.id _)
        (fun _ => rfl) γf μp μaway)
    have hfinite : IsFiniteMeasureOnCompacts (productSubgroupMeasure Cp Caway μp μaway) :=
      productSubgroupMeasure_finiteOnCompacts Cp Caway μp μaway
    let hBprod : BorelSpace (Subgroup.prod Cp Caway) :=
      Subtype.borelSpace (· ∈ Subgroup.prod Cp Caway)
    let hBf : BorelSpace Cf := Subtype.borelSpace (· ∈ Cf)
    exact @IsFiniteMeasureOnCompacts.map _ _ _ _ hBprod _ _ hBf
      (productSubgroupMeasure Cp Caway μp μaway) hfinite
      (twistedCentralizerProductEquiv e.symm (MonoidHom.id _) (MonoidHom.id _) (MonoidHom.id _)
        (fun _ => rfl) γf).toHomeomorph
  let : SigmaFinite μf := sigmaFinite_of_locallyFinite
  have hf : IsCompatible Cf mf μf νf :=
    splitFiniteOrbitalMeasure_isCompatible p γf mp maway μp μaway νp νaway hp haway
  have hprod := realFiniteOrbitalMeasure_isCompatible γ m₁ mf μ₁ μf ν₁ νf h₁ hf
  let : d.centralizer.IsMulRightInvariant := d.rightInvariant
  let : IsFiniteMeasureOnCompacts d.centralizer := d.finiteOnCompacts
  let : d.centralizer.IsOpenPosMeasure := d.openPos
  have hprod' : IsCompatible (centralizer σ γ)
      (realFiniteAmbientMeasure m₁ mf) d.centralizer (realFiniteOrbitalMeasure γ ν₁ νf) := by
    convert hprod using 1
  have hν := d.orbital_compatible.unique (isClosed_twistedCentralizer_id (rationalPoint σ γ)) hprod'
  let := leftQuotient_locallyCompactSpace C₁
  let := leftQuotient_locallyCompactSpace Cp
  let := leftQuotient_locallyCompactSpace Caway
  let := leftQuotient_locallyCompactSpace Cf
  let := (leftQuotient_isOpenQuotientMap C₁).secondCountableTopology
  let := (leftQuotient_isOpenQuotientMap Cp).secondCountableTopology
  let := (leftQuotient_isOpenQuotientMap Caway).secondCountableTopology
  let := (leftQuotient_isOpenQuotientMap Cf).secondCountableTopology
  let := h₁.regular
  let := hp.regular
  let := haway.regular
  let := hf.regular
  let : SigmaFinite νp := sigmaFinite_of_locallyFinite
  let : SigmaFinite νaway := sigmaFinite_of_locallyFinite
  have hfin : orbitalIntegral γf νf (fun x => fp (e x).1 * faway (e x).2) =
      orbitalIntegral γp νp fp * orbitalIntegral γaway νaway faway :=
    @twistedOrbitalIntegral_product Gp Gaway Gf _ _ _ _ _ _ e.symm
      (MonoidHom.id _) (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl) γf
      inferInstance inferInstance
      _ (leftQuotient_borelSpace _) _ (leftQuotient_borelSpace _)
      _ (leftQuotient_borelSpace _) νp νaway inferInstance
      (inferInstance : SFinite νp) (inferInstance : SFinite νaway) fp faway
  change ((d.rational Set.univ).toReal : ℂ) * orbitalIntegral (rationalPoint σ γ) d.orbital
    (orbitTest σ fInf (fun x => fp (e x).1 * faway (e x).2) γ) = _
  rw [hν, orbitalIntegral_orbitTest, hfin, mul_assoc (orbitalIntegral _ _ _)]

end Langlands.Shimura.KottwitzGlobal
