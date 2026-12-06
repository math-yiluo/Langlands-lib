import Langlands.Shimura.PEL.HarrisKottwitzOrbitalCompatibility
import Langlands.Shimura.PEL.HarrisKottwitzProductHaar

/-! # Haar measure at a split Harris level -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

open NumberField _root_.Algebra MeasureTheory Set Topology
open Langlands.Global Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.KottwitzReal Langlands.Shimura.KottwitzUnramified

namespace Langlands.Shimura.KottwitzGlobal

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  {σ : AlgebraInvolution ℚ A}

section Finite

local notation "Gf" => (σ).FiniteAdelicPoints

attribute [local instance] finiteAdelicMeasurableSpace finiteAdelicBorelSpace

variable (p : ℕ) [Fact p.Prime]

local notation "Gp" => (σ).Points (FiniteCompletion ℚ (rationalPrimePlace p))
local notation "Gaway" => (σ).PrimeToPoints p

attribute [local instance] localPointsMeasurableSpace localPointsBorelSpace
  primeToPointsMeasurableSpace primeToPointsBorelSpace

/-- The measure on the finite adelic group obtained from measures at `p` and away from `p`. -/
def splitFiniteAmbientMeasure (μp : Measure Gp) (μaway : Measure Gaway) : Measure Gf :=
  (μp.prod μaway).map (localSplit p σ).symm

private theorem secondCountableTopology_localPoints [SecondCountableTopology Gf] :
    SecondCountableTopology Gp :=
  ((localSplit p σ).symm.toHomeomorph.isEmbedding.comp
    (isEmbedding_prodMkLeft (1 : Gaway))).secondCountableTopology

variable (J : CompactOpenLevel σ.FiniteAdelicPoints)
  {Lp : Subgroup (σ.Points (FiniteCompletion ℚ (rationalPrimePlace p)))}
  {Kaway : Subgroup (σ.PrimeToPoints p)}
  (hsplit : J.subgroup.map (σ.finiteAdelicPointsSplit p
        (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (σ.dividingLocalMap p
        ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)

include hsplit in
private theorem split_level_preimage :
    (localSplit p σ).symm ⁻¹' (J.subgroup : Set Gf) = (Lp : Set Gp) ×ˢ (Kaway : Set Gaway) := by
  ext y
  let x := (localSplit p σ).symm y
  change x ∈ J.subgroup ↔ y.1 ∈ Lp ∧ y.2 ∈ Kaway
  have hy : localSplit p σ x = y := (localSplit p σ).apply_symm_apply y
  have hx : x ∈ J.subgroup ↔ (localSplit p σ x).1 ∈ Lp ∧ (localSplit p σ x).2 ∈ Kaway := by
    let e := σ.finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero
    have hmap : e x ∈ J.subgroup.map e.toMulEquiv.toMonoidHom ↔ x ∈ J.subgroup :=
      Subgroup.mem_map_iff_mem e.injective
    rw [← hmap, show e = σ.finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero from rfl, hsplit]
    simp only [Subgroup.mem_prod, Subgroup.mem_comap, localSplit_apply, dividingLocalEquiv_apply]
    rfl
  simpa only [hy] using hx

include hsplit in
/-- The finite adelic product measure has mass one on a split level whose factors have mass one. -/
theorem splitFiniteAmbientMeasure_level [SecondCountableTopology Gf]
    (μp : Measure Gp) (μaway : Measure Gaway) [SFinite μaway]
    (hp : μp (Lp : Set Gp) = 1) (haway : μaway (Kaway : Set Gaway) = 1) :
    splitFiniteAmbientMeasure p μp μaway (J.subgroup : Set Gf) = 1 := by
  let : SecondCountableTopology Gp := secondCountableTopology_localPoints (σ := σ) p
  have hm : Measurable ((localSplit p σ).symm : Gp × Gaway → Gf) :=
    (localSplit p σ).symm.continuous.measurable
  have hJ : MeasurableSet (J.subgroup : Set Gf) := J.openSubgroup.isOpen.measurableSet
  rw [splitFiniteAmbientMeasure, Measure.map_apply hm hJ,
    split_level_preimage p J hsplit, Measure.prod_prod, hp, haway, one_mul]

private def levelPositiveCompacts (J : CompactOpenLevel σ.FiniteAdelicPoints) :
    TopologicalSpace.PositiveCompacts Gf :=
  ⟨⟨J.subgroup, J.isCompact⟩,
    J.openSubgroup.isOpen.interior_eq.symm ▸ ⟨1, J.subgroup.one_mem⟩⟩

include hsplit in
/-- The product of normalized factor Haar measures is the Haar measure normalized by `J`. -/
theorem splitFiniteAmbientMeasure_eq_haarMeasure [SecondCountableTopology Gf]
    (μp : Measure Gp) (μaway : Measure Gaway) [SFinite μaway]
    [μp.IsHaarMeasure] [μaway.IsHaarMeasure]
    (hp : μp (Lp : Set Gp) = 1) (haway : μaway (Kaway : Set Gaway) = 1) :
    splitFiniteAmbientMeasure p μp μaway = Measure.haarMeasure (levelPositiveCompacts J) := by
  let : SecondCountableTopology Gp := secondCountableTopology_localPoints (σ := σ) p
  let μf := splitFiniteAmbientMeasure p μp μaway
  let : μf.IsHaarMeasure := (localSplit p σ).symm.isHaarMeasure_map (μp.prod μaway)
  exact ((Measure.haarMeasure_eq_iff (levelPositiveCompacts J) μf).mpr
    (splitFiniteAmbientMeasure_level p J hsplit μp μaway hp haway)).symm

end Finite

section Global

variable {E F : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

local notation "τ" => D.rationalInvolution
local notation "G₁" => normOne τ
local notation "Gf" => (τ).FiniteAdelicPoints

attribute [local instance] finiteAdelicMeasurableSpace finiteAdelicBorelSpace
  localPointsMeasurableSpace localPointsBorelSpace primeToPointsMeasurableSpace
  primeToPointsBorelSpace

/-- At a split compact open level the normalized Harris product Haar measure is
the transported product of the real, local and away measures. -/
theorem productHaarMeasure_eq_split (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (p : ℕ) [Fact p.Prime] (μ₁ : Measure G₁) [μ₁.IsHaarMeasure]
    (J : CompactOpenLevel Gf)
    {Lp : Subgroup ((τ).Points (FiniteCompletion ℚ (rationalPrimePlace p)))}
    {Kaway : Subgroup ((τ).PrimeToPoints p)}
    (hsplit : J.subgroup.map ((τ).finiteAdelicPointsSplit p
        (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap ((τ).dividingLocalMap p
        ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)
    (μp : Measure ((τ).Points (FiniteCompletion ℚ (rationalPrimePlace p))))
    (μaway : Measure ((τ).PrimeToPoints p))
    [SFinite μaway] [μp.IsHaarMeasure] [μaway.IsHaarMeasure]
    (hp : μp (Lp : Set ((τ).Points (FiniteCompletion ℚ (rationalPrimePlace p)))) = 1)
    (haway : μaway (Kaway : Set ((τ).PrimeToPoints p)) = 1) :
    (productHaarMeasure D C hdiv μ₁ J.subgroup J.openSubgroup.isOpen J.isCompact).1 =
      realFiniteAmbientMeasure μ₁ (splitFiniteAmbientMeasure p μp μaway) := by
  let : SecondCountableTopology (QuotientPoints τ) :=
    (quotientPoints_polishSpace D C).toSecondCountableTopology
  let : SecondCountableTopology (G₁ × Gf) :=
    inferInstanceAs (SecondCountableTopology (QuotientPoints τ))
  let : SecondCountableTopology Gf := (isEmbedding_prodMkRight (1 : G₁)).secondCountableTopology
  rw [splitFiniteAmbientMeasure_eq_haarMeasure p J hsplit μp μaway hp haway]
  rfl

end Global

end Langlands.Shimura.KottwitzGlobal
