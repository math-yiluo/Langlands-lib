import Langlands.Covering.KazhdanPatterson.KPCharacterLiftTransport
import Langlands.Covering.KazhdanPatterson.KPScalarPowerCharacters
import Langlands.Covering.KazhdanPatterson.KPCuspidalHeadCriterion
import Langlands.Covering.KazhdanPatterson.KPMetaplecticCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.KPLinearLiftUniquenessStatement
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact
import Langlands.Representation.Classification.ConstituentCompatibilityAlgebraicProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetTensorScalars

/-! # Linear heads attached to square-integrable lifts -/

namespace Langlands.KazhdanPatterson

open MeasureTheory (Measure)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)
open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment IsSegmentHead)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n r : ℕ}

/-- The central character of an irreducible genuine representation is genuine. -/
theorem kpGenuine_of_scalarCharacter
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (L : KPGenuineSmoothRep.{0, 0} σ D.topology ε)
    (ωt : Subgroup.center σ.Extension →* ℂˣ) :
    letI := D.topology
    L.obj.IsIrreducible → HasScalarCharacter L.obj.representation
      (Subgroup.center σ.Extension).subtype ωt →
    ∀ a, ωt ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a := by
  let := D.topology
  intro hi hω a
  let : L.obj.representation.IsIrreducible := hi
  let : Nontrivial L.obj :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ σ.Extension) L.obj.representation.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : L.obj)
  exact Units.ext (smul_left_injective ℂ hv
    ((hω ⟨inl σ a, σ.inl_mem_center a⟩ v).symm.trans (L.property a v)))

variable [CharZero F] [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hr : 0 < r) (c : ℤ)
  (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)


variable (D : LocalSplitData (projection ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)))) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (L : KPGenuineSmoothRep.{0, 0} ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)) D.topology ε)
  (hFK : KPMetaplecticCorrespondenceStatement)

include hH hr hψ hFK

set_option maxHeartbeats 1400000
/-- For a fixed genuine central character, the correspondence provides a linear lift whose
scalar character is its restriction along the scalar power section. -/
theorem exists_kpLinearLift_with_character (ωt : Subgroup.center ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ) :
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)).Extension ⧸ Subgroup.center ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)).Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    L.obj.IsIrreducible →
    (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) →
    HasScalarCharacter L.obj.representation (Subgroup.center ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)).Extension).subtype ωt →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ (GeneralLinear r F) W) (ω : Fˣ →* ℂˣ),
      π.IsIrreducible ∧ JacquetLanglands.IsEssentiallySquareIntegrable π ∧
      HasScalarCharacter π GeneralLinear.scalar ω ∧ (∀ ζ : rootsOfUnity n F, ω ζ = 1) ∧
      IsKPCharacterLift hn (steinbergKPCocycle hc ψ n hn hA H 0) H c D ε L.obj.representation π ∧
      ∀ z, ωt ⟨scalarPowerLift ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)) n z, scalarPowerLift_mem_center ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)) n hA z⟩ = ω z := by
  let := D.topology
  let := D.isTopologicalGroup
  intro _ hi hsq hωt
  have hg := kpGenuine_of_scalarCharacter _ D ε L ωt hi hωt
  obtain ⟨p, hp⟩ := exists_kpScalarPowerHom hA H c ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c))
    (twistedSteinberg_torusLaw hA H c hζ hn hH hc ψ hψ)
  let ω := ωt.comp p
  have hcomp (z : Fˣ) : ωt ⟨scalarPowerLift ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)) n z, scalarPowerLift_mem_center ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)) n hA z⟩ = ω z :=
    congrArg ωt (hp z).symm
  obtain ⟨W, hW, mW, π, ⟨hirr, hs, hω⟩, hl, _⟩ :=
    (hFK F n hζ hn hA H hH r hr c hc ψ hψ D ε ω ωt hg hcomp).2 L ⟨hi, hsq, hωt⟩
  refine ⟨W, hW, mW, π, ω, hirr, hs, hω, fun ζ => ?_, hl, hcomp⟩
  have he : p ζ = 1 := (hp ζ).trans (Subtype.ext (scalarPowerLift_eq_one ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)) ζ.property))
  exact (congrArg ωt he).trans (map_one ωt)

/-- Uniqueness on the linear side forces the compatibility of the two scalar characters
for any essentially square-integrable pair in the lift relation with trivial linear restriction. -/
theorem scalarPowerLift_character_of_lift (hu : KPLinearLiftUniquenessStatement)
    (ωt : Subgroup.center ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ) {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear r F) W) (ω : Fˣ →* ℂˣ) :
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)).Extension ⧸ Subgroup.center ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)).Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) →
    HasScalarCharacter L.obj.representation (Subgroup.center ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)).Extension).subtype ωt →
    JacquetLanglands.IsEssentiallySquareIntegrable π → HasScalarCharacter π GeneralLinear.scalar ω →
    (∀ ζ : rootsOfUnity n F, ω ζ = 1) → IsKPCharacterLift hn (steinbergKPCocycle hc ψ n hn hA H 0) H c D ε L.obj.representation π →
    ∀ z, ωt ⟨scalarPowerLift ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)) n z, scalarPowerLift_mem_center ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)) n hA z⟩ = ω z := by
  let := D.topology
  let := D.isTopologicalGroup
  intro _ hsq hωt hπ hω htriv hlift
  obtain ⟨W', _, _, π', ω', hi', hπ', hω', ht', hl', hc'⟩ :=
    exists_kpLinearLift_with_character hζ hn hA H hH hr c hc ψ hψ D ε L hFK ωt hlift.1 hsq hωt
  obtain ⟨e⟩ := hu F n hζ hn hA H hH r hr c hc ψ hψ D ε _ L.obj.representation W π W' π'
    ω ω' hπ hω htriv hπ' hω' ht' hlift hl'
  have he := eq_of_hasScalarCharacter hi' hω'
    (hω.of_surjective e.toIntertwiningMap e.toLinearEquiv.surjective)
  exact he ▸ hc'

/-- Classification on the linear side supplies a segment head, the scalar character of its
base, and the compatibility on the scalar powers of the original representation. -/
theorem exists_kpLinearHeadLift (hGL : AllFieldBZ.SegmentHeadSquareIntegrableStatement)
    (ωt : Subgroup.center ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ) :
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)).Extension ⧸ Subgroup.center ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)).Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    L.obj.IsIrreducible →
    (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) →
    HasScalarCharacter L.obj.representation (Subgroup.center ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)).Extension).subtype ωt →
    let T₀ : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
    ∃ (Δ : Segment.{0, 0} T₀) (h : r = Δ.degree)
        (A : GeneralLinear.SupercuspidalRep.{0, 0} (F := F) (n := Δ.rank))
        (ωρ : Fˣ →* ℂˣ) (π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F)) (ω : Fˣ →* ℂˣ),
      Δ.base.IsRepresentedBy A ∧ HasScalarCharacter A.obj.representation GeneralLinear.scalar ωρ ∧
      IsSegmentHead T₀ Δ π ∧ HasScalarCharacter π.representation GeneralLinear.scalar ω ∧
      (∀ ζ : rootsOfUnity n F, ω ζ = 1) ∧
      IsKPCharacterLift hn (steinbergKPCocycle hc ψ n hn hA H 0) H c D ε L.obj.representation
        (π.representation.comp (GeneralLinear.reindex (finCongr h)).toMonoidHom) ∧
      ∀ z, ωt ⟨scalarPowerLift ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)) n z, scalarPowerLift_mem_center ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)) n hA z⟩ = ω z := by
  let := D.topology
  let := D.isTopologicalGroup
  intro _ hi hsq hωt T₀
  obtain ⟨W, _, _, π, ω, hirr, hs, hω, ht, hl, hcomp⟩ :=
    exists_kpLinearLift_with_character hζ hn hA H hH hr c hc ψ hψ D ε L hFK ωt hi hsq hωt
  obtain ⟨Δ, h, π', hhead, ⟨e⟩⟩ := (hGL F).1 r hr W π hirr hs
  obtain ⟨A, hrep, hq⟩ := hhead
  obtain ⟨ωρ, hωρ⟩ := AllFieldBZ.Classification.SegmentFullJacquet.exists_hasScalarCharacter T₀ A
  refine ⟨Δ, h, A, ωρ, π', ω, hrep, hωρ, ⟨A, hrep, hq⟩, ?_, ht, hl.of_equiv_right e, hcomp⟩
  have he := hω.of_surjective e.toIntertwiningMap e.toLinearEquiv.surjective
  have hreindex (a : Fˣ) : GeneralLinear.reindex (finCongr h) (GeneralLinear.scalar a) =
      GeneralLinear.scalar a := by
    subst r
    rw [GeneralLinear.reindex_finCongr_rfl]
    rfl
  intro z v
  have hv := he z v
  change π'.representation (GeneralLinear.reindex (finCongr h) (GeneralLinear.scalar z)) v = _ at hv
  rw [hreindex] at hv
  exact hv

end Langlands.KazhdanPatterson
