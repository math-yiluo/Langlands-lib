import Langlands.Covering.KazhdanPatterson.KPLeviBlockTransport
import Langlands.Covering.KazhdanPatterson.KPLeviDiscreteProduct
import Langlands.Covering.KazhdanPatterson.KPLeviDiagonalLifts

/-! # Discrete summands of a covered block as lower-rank KP summands -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global Analysis GeneralLinear KTheory Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (inl)
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r s k : ℕ} {c : ℤ}

/-- One genuine discrete summand on a quotient of a covered group. -/
structure GenuineBlockSummand {H A : Type} [Group H] [Group A] (Δ : Subgroup H)
    [MeasurableSpace (LeftCosetSpace Δ)] (ι : A →* H) (ε : A →* ℂˣ) where
  ν : Measure (LeftCosetSpace Δ)
  hν : ∀ h, MeasurePreserving (LeftCosetSpace.rightTranslate Δ h) ν ν
  hfin : IsFiniteMeasure ν
  hne : ν ≠ 0
  W : Submodule ℂ (Lp ℂ 2 ν)
  genuine : ∀ x ∈ W, ∀ a, blockQuotientL2Action ν hν (ι a) x = (ε a : ℂ) • x
  irred : IsIrreducibleSubrepresentation (blockQuotientL2Action ν hν) W

/-- Pull a discrete summand back through an equivariant identification
of automorphic quotients preserving the action of the coefficient group. -/
def KPDiscreteLeviBlock.ofEquivariant (D : KPTraceCoverData hζ (s+1) c)
    {H : Type} [Group H] {Δ : Subgroup H} [MeasurableSpace (LeftCosetSpace Δ)]
    {ι : rootsOfUnity n K →* H} {ε : rootsOfUnity n K →* ℂˣ}
    (e : D.datum.cocycle.Extension ≃* H)
    (q : letI := D.topology; KPAutomorphicQuotient D.datum D.rationalLift ≃ᵐ LeftCosetSpace Δ)
    (he : ∀ g x, q (LeftCosetSpace.rightTranslate (kpAutomorphicSubgroup D.datum D.rationalLift) g x) =
      LeftCosetSpace.rightTranslate Δ (e g) (q x))
    (hι : ∀ a, e (inl D.datum.cocycle a) = ι a) (hε : D.ε.val = ε)
    (S : GenuineBlockSummand Δ ι ε) : KPDiscreteLeviBlock hζ c s := by
  letI := D.topology
  let μ := S.ν.map q.symm
  have hμ : IsKPQuotientRightInvariant D.datum D.rationalLift μ :=
    fun g => measurePreserving_pullback q (S.hν (e g)) (he g)
  have hq : MeasurePreserving q μ S.ν :=
    MeasurePreserving.symm q.symm (q.symm.measurable.measurePreserving S.ν)
  letI := S.hfin
  refine ⟨D, μ, hμ, inferInstance, (Measure.map_ne_zero_iff q.symm.measurable.aemeasurable).2 S.hne,
    S.W.map (quotientL2Pullback q hq).toLinearEquiv.toLinearMap,
    ?_, blockQuotientL2Action_irreducible e q he hμ S.hν hq S.irred⟩
  rintro _ ⟨x,hx,rfl⟩ a
  change blockQuotientL2Action μ hμ (inl D.datum.cocycle a) (quotientL2Pullback q hq x) =
    (D.ε.val a : ℂ) • quotientL2Pullback q hq x
  rw [← blockQuotientL2Action_intertwines e q he hμ S.hν hq, hι, S.genuine x hx, map_smul, hε]

namespace KPTraceCoverData
variable (C : KPTraceCoverData hζ r c) (B : BlockShape r)

/-- Discrete spectrum data on a single block of the ambient cover,
with the Borel structure from its subspace and quotient topologies. -/
abbrev CoveredBlockSummand (i : Fin B.length) :=
  letI := C.topology
  letI := C.datum.adelicTopology
  letI : MeasurableSpace (LeftCosetSpace (C.coveredBlockAutomorphicSubgroup B i)) := borel _
  GenuineBlockSummand (C.coveredBlockAutomorphicSubgroup B i)
    (coveredBlockCoefficient (kpNumberFieldAdelicProjection C.datum) B (inl C.datum.cocycle)
      (kpNumberFieldAdelicProjection_inl C.datum) i) C.ε.val

end KPTraceCoverData

/-- Realize the given summand of an ambient covered block on the
lower-rank KP quotient with the same coefficient character. -/
def KPDiscreteLeviBlock.ofCoveredBlock (C : KPTraceCoverData hζ r c)
    {l : Fin k → ℕ} (hs : ∑ i, (l i + 1) = r) (hr : 0 < r)
    (X : ∀ i, KPTraceCoverData hζ (l i + 1) c) (i : Fin k) (hε : (X i).ε = C.ε)
    (S : C.CoveredBlockSummand (kpLeviShape l hs) i) : KPDiscreteLeviBlock hζ c (l i) := by
  let B := kpLeviShape l hs
  letI := C.topology
  letI := (X i).topology
  letI := C.datum.adelicTopology
  letI := (X i).datum.adelicTopology
  letI : MeasurableSpace (LeftCosetSpace (C.coveredBlockAutomorphicSubgroup B i)) := borel _
  haveI : BorelSpace (LeftCosetSpace (C.coveredBlockAutomorphicSubgroup B i)) := ⟨rfl⟩
  haveI : BorelSpace (KPAutomorphicQuotient (X i).datum (X i).rationalLift) := ⟨rfl⟩
  exact ofEquivariant (X i) (C.fullBlockEquiv B X hr i)
    (C.blockQuotientHomeomorph B X hr i).toMeasurableEquiv
    (C.blockQuotientHomeomorph_rightTranslate B X hr i) (C.fullBlockEquiv_inl B X hr i)
    (congrArg (fun χ => χ.val) hε) S

end Langlands.KazhdanPatterson
