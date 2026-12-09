import Langlands.BaseChange.CyclicInductionFundamentalLemmaStatement
import Langlands.BaseChange.CyclicInductionMatchingRingEquiv
import Langlands.BaseChange.ExactNormCentralizer
import Langlands.BaseChange.SphericalHeckeFieldPullback
import Langlands.ClassFieldTheory.Local.NormExistenceOrder
import Langlands.ClassFieldTheory.Local.UniverseZero.UniverseZeroModel
import Mathlib.Algebra.Algebra.Shrink

/-! # Upper field universe transport for the cyclic induction fundamental lemma -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.BaseChange

open MeasureTheory Langlands.JacquetLanglands Langlands.Unramified
open Langlands.ClassFieldTheory.Local (normSubgroup_eq_of_baseAlgEquiv)
open Langlands.LocalClassField.UniverseZero (padicField_small)

universe u v w

/-- Conjugating the generator along a base algebra equivalence preserves cyclicity. -/
theorem IsCyclicAlgebra.autCongr {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] {σ : E ≃ₐ[F] E} {d : ℕ}
    (h : IsCyclicAlgebra σ d) (e : E ≃ₐ[F] L) :
    IsCyclicAlgebra (e.autCongr σ) d := by
  have : Module.Finite F E := h.1
  refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,
    e.symm.toLinearEquiv.finrank_eq.trans h.2.1, inferInstance,
    (e.autCongr.orderOf_eq σ).trans h.2.2.2.1, ?_⟩
  intro x hx
  have hfixed : σ (e.symm x) = e.symm x := e.injective (hx.trans (e.apply_symm_apply x).symm)
  obtain ⟨a, ha⟩ := h.2.2.2.2 _ hfixed
  exact ⟨a, by rw [← e.commutes, ha, e.apply_symm_apply]⟩

/-- Matching pulls back along an isomorphism of the upper field, with the lower
field, lower Haar measure and lower test fixed. -/
theorem areKappaMatching_pullbackUpper
    {F E L : Type*} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [IsModuleTopology F E]
    [TopologicalSpace L] [IsTopologicalRing L] [T2Space L] [IsModuleTopology F L]
    {m d : ℕ} [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    [MeasurableSpace (GeneralLinear m L)] [BorelSpace (GeneralLinear m L)]
    (e : E ≃ₐ[F] L) (he : Continuous e) (he' : Continuous e.symm)
    (b : Module.Basis (Fin d) F E) (σ : E ≃ₐ[F] E) (κ : Fˣ →* Circle) (x : E)
    (μG : Measure (GeneralLinear (m * d) F)) (μH : Measure (GeneralLinear m E))
    (φ : GeneralLinear (m * d) F → ℂ) (f : GeneralLinear m L → ℂ) :
    let c := generalLinearRingEquiv (n := m) e.toRingEquiv he he'
    AreKappaMatching (basisUnderRingEquiv (RingEquiv.refl F) e.toRingEquiv (fun a => e.commutes a) b)
        κ (e.autCongr σ) (e x) μG (μH.map c) φ f →
      AreKappaMatching b κ σ x μG μH φ (f ∘ c) := by
  intro c h
  have hId : (generalLinearRingEquiv (n := m * d) (RingEquiv.refl F)
      continuous_id continuous_id : GeneralLinear (m * d) F → _) = id :=
    funext <| fun g => Matrix.GeneralLinearGroup.ext fun _ _ => rfl
  have hσ (y : E) : e (σ y) = (e.autCongr σ) (e y) := by
    change e (σ y) = e (σ (e.symm (e y)))
    rw [e.symm_apply_apply]
  have hκ : κ.comp (Units.map (RingEquiv.refl F).toMonoidHom) = κ := by
    ext a
    rfl
  have hp := cyclicInductionMatchingRingEquiv F E F L m d
    (RingEquiv.refl F) e.toRingEquiv continuous_id continuous_id he he'
    (fun a => e.commutes a) b σ (e.autCongr σ) hσ κ x μG μH φ f
  dsimp only at hp
  rw [hId, Measure.map_id, hκ] at hp
  exact hp h

section PadicModel

variable {p : ℕ} [Fact p.Prime]

/-- A p-adic field modeled in the universe supplied by a smallness witness. -/
def padicFieldModel (E : PadicField.{u} p) [Small.{v} E.Carrier] : PadicField.{v} p where
  Carrier := Shrink.{v} E.Carrier
  finiteDimensional := Module.Finite.equiv (Shrink.algEquiv (Padic p) E.Carrier).toLinearEquiv.symm

/-- The coefficient equivalence from the model to the original p-adic field. -/
def padicFieldModelEquiv (E : PadicField.{u} p) [Small.{v} E.Carrier] :
    (padicFieldModel.{u, v} E).Carrier ≃ₐ[Padic p] E.Carrier :=
  Shrink.algEquiv (Padic p) E.Carrier

/-- The model inherits its algebra structure over any base of the original field. -/
@[instance_reducible]
def padicFieldModelAlgebra (F : Type*) [CommSemiring F] (E : PadicField.{u} p)
    [Small.{v} E.Carrier] [Algebra F E.Carrier] : Algebra F (padicFieldModel.{u, v} E).Carrier :=
  show Algebra F (Shrink.{v} E.Carrier) from inferInstance

end PadicModel

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private theorem isSatakeCharacter_pullback {p : ℕ} [Fact p.Prime]
    (L : PadicField.{v} p) (E : PadicField.{u} p) (q : L.Carrier ≃ₐ[Padic p] E.Carrier) (r : ℕ)
    {t : Eigenvalues (r + 1)} {ω : SphericalHeckeAlgebra L r →ₐ[ℂ] ℂ}
    (hω : IsSatakeCharacter L r t ω) :
    IsSatakeCharacter E r t (ω.comp (sphericalHeckeFieldPullback L E q r)) := by
  intro i
  rw [AlgHom.comp_apply, sphericalHeckeFieldPullback_standard, hω i]
  simp only [standardHeckeScalar, PadicField.CanonicalTransport.residueCardinality_eq L E q]

/-- The fundamental lemma can be used with the upper field in any universe. -/
abbrev CyclicInductionFundamentalLemmaUniverseStatement : Prop :=
  CyclicInductionFundamentalLemmaStatement.{u, v} → CyclicInductionFundamentalLemmaStatement.{u, w}

set_option maxHeartbeats 1300000 in
/-- Transport the normalized spherical comparison across a p-adic field equivalence. -/
theorem cyclicInductionFundamentalLemma_of_upperUniverse :
    CyclicInductionFundamentalLemmaUniverseStatement.{u, v, w} := by
  intro hFL p _ F E _ _ _ σ d rG rH hn hcyc hRam hp κ hκ b hb x hx heig B hB φ
  let : Small.{0} E.Carrier := padicField_small E
  let : Small.{v} E.Carrier := small_lift E.Carrier
  let L : PadicField.{v} p := padicFieldModel E
  let q : L.Carrier ≃ₐ[Padic p] E.Carrier := padicFieldModelEquiv E
  let : Algebra F.Carrier L.Carrier := padicFieldModelAlgebra F.Carrier E
  let e : E.Carrier ≃ₐ[F.Carrier] L.Carrier := (Shrink.algEquiv F.Carrier E.Carrier).symm
  have : IsScalarTower (Padic p) F.Carrier L.Carrier := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    apply q.injective
    change q (algebraMap (Padic p) L.Carrier a) =
      e.symm (algebraMap F.Carrier L.Carrier (algebraMap (Padic p) F.Carrier a))
    rw [q.commutes, e.symm.commutes, ← IsScalarTower.algebraMap_apply]
  have : FiniteDimensional F.Carrier L.Carrier := Module.Finite.equiv e.toLinearEquiv
  have : IsModuleTopology F.Carrier E.Carrier := isModuleTopology_padic_extension F E
  have : IsModuleTopology F.Carrier L.Carrier := isModuleTopology_padic_extension F L
  have he : Continuous e := VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv E L q.symm
  have he' : Continuous e.symm := VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv L E q
  let σ' := e.autCongr σ
  let b' := basisUnderRingEquiv (RingEquiv.refl F.Carrier) e.toRingEquiv (fun a => e.commutes a) b
  have hRam' : L.canonicalTopologicalData.ramificationIndex = F.canonicalTopologicalData.ramificationIndex := by
    have ho := PadicField.CanonicalTransport.ord_map E L q.symm (p : E.Carrier)
    rw [map_natCast] at ho
    change (L.canonicalTopologicalData.ord (p : L.Carrier)).toNat = _
    rw [ho]
    exact hRam
  have hκ' : κ.ker = LocalClassField.normSubgroup F.Carrier L.Carrier :=
    hκ.trans (normSubgroup_eq_of_baseAlgEquiv F.Carrier E.Carrier L.Carrier e)
  have hAbs (z : E.Carrier) : LocalField.residueNormalizedAbsoluteValue L.Carrier (e z) =
      LocalField.residueNormalizedAbsoluteValue E.Carrier z :=
    residueNormalizedAbsoluteValue_ringEquiv e.toRingEquiv he he' z
  have hRepr (z : E.Carrier) (i : Fin d) : b'.repr (e z) i = b.repr z i :=
    basisUnderRingEquiv_repr_apply (RingEquiv.refl F.Carrier) e.toRingEquiv (fun a => e.commutes a) b z i
  have hb' (y : L.Carrier) : LocalField.residueNormalizedAbsoluteValue L.Carrier y ≤ 1 ↔
      ∀ i, LocalField.residueNormalizedAbsoluteValue F.Carrier (b'.repr y i) ≤ 1 := by
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [hAbs]
    simpa only [hRepr] using hb z
  have hx' : LocalField.residueNormalizedAbsoluteValue L.Carrier (e x) = 1 :=
    (hAbs x).trans hx
  have heig' : σ' (e x) = (-1) ^ ((rH + 1) * (d - 1)) * e x := by
    change e (σ (e.symm (e x))) = _
    rw [e.symm_apply_apply, heig]
    simp only [map_mul, map_pow, map_neg, map_one]
  let B' := (sphericalHeckeFieldPullback L E q rH).comp B
  have hB' : IsUnramifiedInductionHeckeHom F L d rG rH B' := by
    intro s t ωF ωL hst hωF hωL
    have h := hB s t ωF (ωL.comp (sphericalHeckeFieldPullback L E q rH)) hst hωF
      (isSatakeCharacter_pullback L E q rH hωL)
    simpa only [B', AlgHom.comp_assoc] using h
  let c := generalLinearRingEquiv (n := rH + 1) e.toRingEquiv he he'
  have hMap : (sphericalHaar E rH).map c = sphericalHaar L rH := by
    have hm := (padicMatrixFieldEquiv_measurePreserving E L q.symm rH).map_eq
    have hc : (padicMatrixFieldEquiv E L q.symm (rH + 1) : _ → _) = c := by
      funext g
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      rfl
    rw [hc] at hm
    exact hm
  let reindex := Units.mapEquiv (Matrix.reindexAlgEquiv F.Carrier F.Carrier (finCongr hn)).toMulEquiv
  let μG := Measure.map reindex (sphericalHaar F rG)
  let φG : GeneralLinear ((rH + 1) * d) F.Carrier → ℂ := ⇑φ ∘ reindex.symm
  let f' : GeneralLinear (rH + 1) L.Carrier → ℂ := ⇑(B' φ)
  have hMatch : AreKappaMatching b' κ σ' (e x) μG (sphericalHaar L rH) φG f' :=
    hFL p F L σ' d rG rH hn (hcyc.autCongr e) hRam' hp κ hκ' b' hb' (e x) hx' heig' B' hB' φ
  have hMatch' : AreKappaMatching b' κ σ' (e x) μG ((sphericalHaar E rH).map c) φG f' :=
    hMap.symm ▸ hMatch
  have result := areKappaMatching_pullbackUpper e he he' b σ κ x μG (sphericalHaar E rH) φG f' hMatch'
  have hTest : f' ∘ c = ⇑(B φ) := by
    funext g
    change (B φ) (padicMatrixFieldEquiv L E q (rH + 1) (c g)) = (B φ) g
    apply congrArg (⇑(B φ) : GeneralLinear (rH + 1) E.Carrier → ℂ)
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    exact q.apply_symm_apply (g i j)
  change AreKappaMatching b κ σ x μG (sphericalHaar E rH) φG (f' ∘ c) at result
  rw [hTest] at result
  exact result

end Langlands.BaseChange
