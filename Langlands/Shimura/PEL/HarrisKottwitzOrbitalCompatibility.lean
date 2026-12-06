import Langlands.Shimura.PEL.HarrisKottwitzOrbitalProduct
import Langlands.BaseChange.RegularTransferMeasures

/-! # Compatibility of product orbital measures on the Harris group -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.KottwitzReal Langlands.Shimura.KottwitzUnramified

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private abbrev orbitCentralizer {G : Type*} [Group G] (γ : G) :=
  twistedCentralizer (MonoidHom.id G) γ

private abbrev orbitalCosets {G : Type*} [Group G] (γ : G) :=
  LeftQuotient (orbitCentralizer γ)

section Product

variable {G₁ G₂ G : Type*} [Group G₁] [Group G₂] [Group G]
  [TopologicalSpace G₁] [TopologicalSpace G₂] [TopologicalSpace G]
  [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] [IsTopologicalGroup G]
  [T2Space G₁] [T2Space G₂] [SecondCountableTopology G₁] [SecondCountableTopology G₂]
  [LocallyCompactSpace G₁] [LocallyCompactSpace G₂]
  [MeasurableSpace G₁] [MeasurableSpace G₂] [MeasurableSpace G]
  [BorelSpace G₁] [BorelSpace G₂] [BorelSpace G]
  (e : G₁ × G₂ ≃ₜ* G) (γ : G)

private theorem orbitalProduct_isCompatible
    (μ₁ : Measure G₁) (μ₂ : Measure G₂)
    (μC₁ : Measure (orbitCentralizer (e.symm γ).1))
    (μC₂ : Measure (orbitCentralizer (e.symm γ).2))
    (ν₁ : Measure (orbitalCosets (e.symm γ).1))
    (ν₂ : Measure (orbitalCosets (e.symm γ).2))
    [hS₁ : SigmaFinite μC₁] [hS₂ : SigmaFinite μC₂]
    [hR₁ : μC₁.IsMulRightInvariant] [hR₂ : μC₂.IsMulRightInvariant]
    [hF₁ : IsFiniteMeasureOnCompacts μ₁] [hF₂ : IsFiniteMeasureOnCompacts μ₂]
    [hFC₁ : IsFiniteMeasureOnCompacts μC₁] [hFC₂ : IsFiniteMeasureOnCompacts μC₂]
    (h₁ : IsCompatible (orbitCentralizer (e.symm γ).1) μ₁ μC₁ ν₁)
    (h₂ : IsCompatible (orbitCentralizer (e.symm γ).2) μ₂ μC₂ ν₂) :
    IsCompatible (orbitCentralizer γ) ((μ₁.prod μ₂).map e)
      (twistedCentralizerProductMeasure e (MonoidHom.id _) (MonoidHom.id _)
        (MonoidHom.id _) (fun _ => rfl) γ μC₁ μC₂)
      (twistedOrbitProductMeasure e (MonoidHom.id _) (MonoidHom.id _)
        (MonoidHom.id _) (fun _ => rfl) γ ν₁ ν₂) := by
  exact @twistedOrbitProductMeasure_isCompatible G₁ G₂ G _ _ _ _ _ _ e
    (MonoidHom.id _) (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl) γ
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ₁ μ₂ μC₁ μC₂
    hS₁ hS₂ hR₁ hR₂ hF₁ hF₂ hFC₁ hFC₂
    _ (leftQuotient_borelSpace _) _ (leftQuotient_borelSpace _)
    _ (leftQuotient_borelSpace _) ν₁ ν₂
    (isClosed_twistedCentralizer (MonoidHom.id _) continuous_id _)
    (isClosed_twistedCentralizer (MonoidHom.id _) continuous_id _) h₁ h₂

end Product

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  {σ : AlgebraInvolution ℚ A}

local notation "G₁" => normOne σ
local notation "Gf" => (σ).FiniteAdelicPoints

local instance finiteAdelicMeasurableSpace : MeasurableSpace Gf := borel _
local instance finiteAdelicBorelSpace : BorelSpace Gf := ⟨rfl⟩

section Finite

variable (p : ℕ) [Fact p.Prime]

local notation "Gp" => (σ).Points (FiniteCompletion ℚ (rationalPrimePlace p))
local notation "Gaway" => (σ).PrimeToPoints p

local instance localPointsMeasurableSpace : MeasurableSpace Gp := borel _
local instance localPointsBorelSpace : BorelSpace Gp := ⟨rfl⟩
local instance primeToPointsMeasurableSpace : MeasurableSpace Gaway := borel _
local instance primeToPointsBorelSpace : BorelSpace Gaway := ⟨rfl⟩

variable (γ : σ.FiniteAdelicPoints)

local notation "γp" => (localSplit p σ γ).1
local notation "γaway" => (localSplit p σ γ).2

/-- The product of the local and prime-to-`p` measures on the centralizer of
`γ` in the finite adelic group. -/
def splitFiniteCentralizerMeasure
    (μCp : Measure (orbitCentralizer γp)) (μCaway : Measure (orbitCentralizer γaway)) :
    Measure (orbitCentralizer γ) :=
  @twistedCentralizerProductMeasure Gp Gaway Gf
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (localSplit p σ).symm (MonoidHom.id Gp) (MonoidHom.id Gaway) (MonoidHom.id Gf)
    (fun _ => rfl) γ (borel Gp) (borel Gaway) (borel Gf) μCp μCaway

private theorem secondCountableTopology_primeToPoints [SecondCountableTopology Gf] :
    SecondCountableTopology Gaway :=
  ((localSplit p σ).symm.toHomeomorph.isEmbedding.comp
    (isEmbedding_prodMkRight (1 : Gp))).secondCountableTopology

instance splitFiniteCentralizerMeasure_rightInvariant [SecondCountableTopology Gf]
    (μCp : Measure (orbitCentralizer γp)) (μCaway : Measure (orbitCentralizer γaway))
    [hSaway : SigmaFinite μCaway] [hRp : μCp.IsMulRightInvariant]
    [hRaway : μCaway.IsMulRightInvariant] :
    (splitFiniteCentralizerMeasure p γ μCp μCaway).IsMulRightInvariant := by
  exact @twistedCentralizerProductMeasure_rightInvariant Gp Gaway Gf _ _ _ _ _ _
    (localSplit p σ).symm (MonoidHom.id _) (MonoidHom.id _) (MonoidHom.id _)
    (fun _ => rfl) γ _ _ _ (secondCountableTopology_primeToPoints (σ := σ) p)
    _ _ _ _ _ _ μCp μCaway hSaway hRp hRaway

/-- The transported finite adelic quotient measure satisfies the Weil formula
for the product ambient measure and the product centralizer measure. -/
theorem splitFiniteOrbitalMeasure_isCompatible [SecondCountableTopology Gf]
    (μp : Measure Gp) (μaway : Measure Gaway)
    (μCp : Measure (orbitCentralizer γp)) (μCaway : Measure (orbitCentralizer γaway))
    (νp : Measure (orbitalCosets γp)) (νaway : Measure (orbitalCosets γaway))
    [hSp : SigmaFinite μCp] [hSaway : SigmaFinite μCaway]
    [hRp : μCp.IsMulRightInvariant] [hRaway : μCaway.IsMulRightInvariant]
    [hFp : IsFiniteMeasureOnCompacts μp] [hFaway : IsFiniteMeasureOnCompacts μaway]
    [hFCp : IsFiniteMeasureOnCompacts μCp] [hFCaway : IsFiniteMeasureOnCompacts μCaway]
    (hp : IsCompatible (orbitCentralizer γp) μp μCp νp)
    (haway : IsCompatible (orbitCentralizer γaway) μaway μCaway νaway) :
    IsCompatible (orbitCentralizer γ) ((μp.prod μaway).map (localSplit p σ).symm)
      (splitFiniteCentralizerMeasure p γ μCp μCaway) (splitFiniteOrbitalMeasure p γ νp νaway) := by
  let : SecondCountableTopology Gp :=
    ((localSplit p σ).symm.toHomeomorph.isEmbedding.comp
      (isEmbedding_prodMkLeft (1 : Gaway))).secondCountableTopology
  let : SecondCountableTopology Gaway := secondCountableTopology_primeToPoints (σ := σ) p
  let : T2Space Gp := σ.points_t2Space _
  let : T2Space (PrimeToFiniteAdeles p) := t2Space_primeToFiniteAdeles p
  let : T2Space Gaway := σ.points_t2Space _
  let : LocallyCompactSpace (Gp × Gaway) :=
    (localSplit p σ).toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : LocallyCompactSpace Gp := (isOpenQuotientMap_fst (Y := Gaway)).locallyCompactSpace
  let : LocallyCompactSpace Gaway := (isOpenQuotientMap_snd (X := Gp)).locallyCompactSpace
  exact orbitalProduct_isCompatible (localSplit p σ).symm γ μp μaway μCp μCaway νp νaway
    (hS₁ := hSp) (hS₂ := hSaway) (hR₁ := hRp) (hR₂ := hRaway)
    (hF₁ := hFp) (hF₂ := hFaway) (hFC₁ := hFCp) (hFC₂ := hFCaway) hp haway

end Finite

section Global

private def realFiniteEquiv (σ : AlgebraInvolution ℚ A) :
    normOne σ × (σ).FiniteAdelicPoints ≃ₜ* QuotientPoints σ :=
  ⟨MulEquiv.refl _, continuous_id, continuous_id⟩

/-- The real times finite Haar measure transported to the Borel space of the
quotient by the positive real split centre. -/
def realFiniteAmbientMeasure (μ₁ : Measure G₁) (μf : Measure Gf) : Measure (QuotientPoints σ) :=
  (μ₁.prod μf).map (realFiniteEquiv σ)

variable (γ : σ.similitudes)

local notation "γ∞" => normalized σ ((σ).diagonalPoints ℝ γ)
local notation "γf" => (σ).finiteAdelicDiagonal γ

/-- The product measure on the adelic centralizer after removing the positive
real split centre. -/
def realFiniteCentralizerMeasure
    (μC₁ : Measure (orbitCentralizer γ∞)) (μCf : Measure (orbitCentralizer γf)) :
    Measure (centralizer σ γ) :=
  twistedCentralizerProductMeasure (realFiniteEquiv σ)
    (MonoidHom.id _) (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl)
    (rationalPoint σ γ) μC₁ μCf

instance realFiniteCentralizerMeasure_rightInvariant [SecondCountableTopology Gf]
    (μC₁ : Measure (orbitCentralizer γ∞)) (μCf : Measure (orbitCentralizer γf))
    [hSf : SigmaFinite μCf] [hR₁ : μC₁.IsMulRightInvariant] [hRf : μCf.IsMulRightInvariant] :
    (realFiniteCentralizerMeasure γ μC₁ μCf).IsMulRightInvariant := by
  exact @twistedCentralizerProductMeasure_rightInvariant G₁ Gf (QuotientPoints σ) _ _ _ _ _ _
    (realFiniteEquiv σ) (MonoidHom.id _) (MonoidHom.id _) (MonoidHom.id _)
    (fun _ => rfl) (rationalPoint σ γ) _ _ _ _ _ _ _ _ _ _ μC₁ μCf hSf hR₁ hRf

/-- The product orbital quotient measure is compatible with the real times
finite ambient measure and the product centralizer normalization. -/
theorem realFiniteOrbitalMeasure_isCompatible [SecondCountableTopology Gf]
    (μ₁ : Measure G₁) (μf : Measure Gf)
    (μC₁ : Measure (orbitCentralizer γ∞)) (μCf : Measure (orbitCentralizer γf))
    (ν₁ : Measure (orbitalCosets γ∞)) (νf : Measure (orbitalCosets γf))
    [hS₁ : SigmaFinite μC₁] [hSf : SigmaFinite μCf]
    [hR₁ : μC₁.IsMulRightInvariant] [hRf : μCf.IsMulRightInvariant]
    [hF₁ : IsFiniteMeasureOnCompacts μ₁] [hFf : IsFiniteMeasureOnCompacts μf]
    [hFC₁ : IsFiniteMeasureOnCompacts μC₁] [hFCf : IsFiniteMeasureOnCompacts μCf]
    (h₁ : IsCompatible (orbitCentralizer γ∞) μ₁ μC₁ ν₁)
    (hf : IsCompatible (orbitCentralizer γf) μf μCf νf) :
    IsCompatible (centralizer σ γ) (realFiniteAmbientMeasure μ₁ μf)
      (realFiniteCentralizerMeasure γ μC₁ μCf) (realFiniteOrbitalMeasure γ ν₁ νf) := by
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  exact orbitalProduct_isCompatible (realFiniteEquiv σ) (rationalPoint σ γ)
    μ₁ μf μC₁ μCf ν₁ νf (hS₁ := hS₁) (hS₂ := hSf) (hR₁ := hR₁) (hR₂ := hRf)
    (hF₁ := hF₁) (hF₂ := hFf) (hFC₁ := hFC₁) (hFC₂ := hFCf) h₁ hf

end Global

end Langlands.Shimura.KottwitzGlobal
