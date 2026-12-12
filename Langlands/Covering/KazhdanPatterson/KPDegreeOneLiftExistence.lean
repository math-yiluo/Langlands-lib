import Langlands.Covering.KazhdanPatterson.KPSquareIntegrableLiftExistenceStatement
import Langlands.Covering.KazhdanPatterson.KPLiftCentralCharacters
import Langlands.Covering.KazhdanPatterson.OrderOneCover
import Langlands.BaseChange.TwistedCharacterRegularValues
import Langlands.JacquetLanglands.LocalGroupChange
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # The prescribed unitary character lift in covering degree one -/

namespace Langlands.KazhdanPatterson

open MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- With trivial coefficient group the character lift constant equals one in every rank. -/
theorem kpCharacterLiftConstant_one (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r : ℕ) (c : ℤ) : kpCharacterLiftConstant F r 1 c = 1 := by
  simp [kpCharacterLiftConstant, kpLocalDegreeFactor, kpCenterDegree]

/-- The prescribed unitary lift in arbitrary positive rank when the covering degree is one.
The underlying cocycle and the pairing may be arbitrary with these coefficients. -/
def KPDegreeOneLiftExistenceStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (hn : ((1 : ℕ) : F) ≠ 0) (hA : ∀ a : rootsOfUnity 1 F, a ^ 1 = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity 1 F), ∀ r : ℕ, 0 < r →
    ∀ (c : ℤ) (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity 1 F)),
    let n : ℕ := 1
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      K.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (ω : Fˣ →* ℂˣ) (ωt : Subgroup.center G.Extension →* ℂˣ),
    (∀ a : rootsOfUnity n F, ωt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) →
    (∀ z : Fˣ, ωt ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ = ω z) →
    (∀ z : Fˣ, ‖((ω z : ℂˣ) : ℂ)‖ = 1) →
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    let Rep := KPGenuineSmoothRep.{0, 0} G D.topology ε
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W),
      π.IsIrreducible → JacquetLanglands.IsEssentiallySquareIntegrable π →
      HasScalarCharacter π GeneralLinear.scalar ω →
      ∃ L : Rep, L.obj.IsIrreducible ∧
        (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) ∧
        HasScalarCharacter L.obj.representation (Subgroup.center G.Extension).subtype ωt ∧
        IsKPCharacterLift hn K H c D ε L.obj.representation π

/-- Pull back the linear representation and its character values along the projection. -/
theorem kpDegreeOneLiftExistence : KPDegreeOneLiftExistenceStatement := by
  classical
  intro F _ _ _ _ _ hn hA H r hr c K n G D ε ω ωt _ hcomp hω
  let : TopologicalSpace G.Extension := D.topology
  let : IsTopologicalGroup G.Extension := D.isTopologicalGroup
  dsimp only
  intro W _ _ π hi hs hact
  have hsq := (squareIntegrable_of_unitary_scalarCharacter hr hi hs hact hω).1
  let e := orderOneCoverEquiv G D
  have hadm := isAdmissible_comp_continuousMulEquiv π e hsq.isAdmissible
  have hirr := (isIrreducible_comp_continuousMulEquiv_iff π e).mpr hi
  let V := SmoothRep.of (π.comp e.toMonoidHom) hadm.1
  let L : KPGenuineSmoothRep.{0, 0} G D.topology ε :=
    ⟨V, GenuineSmoothRep.property_of_subsingleton (inl G) ε V⟩
  refine ⟨L, hirr, ?_, ?_, ?_⟩
  · let Q := G.Extension ⧸ Subgroup.center G.Extension
    let : MeasurableSpace Q := borel Q
    let : BorelSpace Q := ⟨rfl⟩
    let := JacquetLanglands.centralQuotientMeasurableSpace F r
    let := JacquetLanglands.centralQuotientBorelSpace F r
    intro μ _
    let := (centralQuotientCongr e).isHaarMeasure_map μ
    exact SmoothRep.IsSquareIntegrableModuloCenter.isEssentiallySquareIntegrableModuloCenter
      (π := V) (isSquareIntegrableModCenter_comp_continuousMulEquiv π e μ (hsq _)).2
  · intro z v
    have hz := G.right_mem_center z.property
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨a, ha⟩ := hz
    have he : (⟨scalarPowerLift G 1 a, scalarPowerLift_mem_center G 1 hA a⟩ :
        Subgroup.center G.Extension) = z := by
      apply Subtype.ext
      apply e.injective
      change projection G (scalarPowerLift G 1 a) = projection G z.val
      rw [projection_scalarPowerLift, pow_one]
      exact ha
    change π (projection G z.val) v = (ωt z : ℂ) • v
    rw [← he, hcomp]
    change π (projection G (scalarPowerLift G 1 a)) v = _
    rw [projection_scalarPowerLift, pow_one]
    exact hact a v
  · let : T2Space F := LocalFieldTopology.t2Space F
    let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
    let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    let : TotallyDisconnectedSpace (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    let : T2Space G.Extension := D.t2Space
    let : LocallyCompactSpace G.Extension := D.locallyCompactSpace
    let : TotallyDisconnectedSpace G.Extension := D.totallyDisconnectedSpace
    refine ⟨hirr, L.property, hi, hadm, hsq.isAdmissible, ?_⟩
    intro x hx
    have hrx : JacquetLanglands.IsRegularSemisimple x := by simpa only [n, pow_one] using hx
    obtain ⟨a, ha⟩ := BaseChange.ordinaryRegularSemisimpleCharacterValues_charZero F r π
      hsq.isAdmissible hi x hrx
    refine ⟨a, fun _ => a, ?_, ?_, ?_⟩
    · apply JacquetLanglands.HasCharacterValue.comp_equiv e
      change JacquetLanglands.HasCharacterValue π hsq.isAdmissible
        (projection G (kpTwistedStarMap hn K H c x)) a
      rw [projection_kpTwistedStarMap, pow_one]
      exact ha
    · intro t ht
      have he : t = x := by simpa only [n, pow_one] using ht
      exact he.symm ▸ ha
    · rw [finsum_cond_eq_sum_of_cond_iff _ (t := {x}) (fun {_} _ => by simp),
        Finset.sum_singleton, kpCharacterLiftConstant_one]
      have hrati : kpTwistedStarLiftRatio hn K H c x x = 1 := Subsingleton.elim _ _
      simp only [pow_one, hrati, map_one, Units.val_one, mul_one, Complex.ofReal_one,
        inv_one, one_mul]

end Langlands.KazhdanPatterson
