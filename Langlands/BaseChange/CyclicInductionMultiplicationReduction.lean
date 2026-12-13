import Langlands.BaseChange.CyclicInductionMatchingUpper
import Langlands.BaseChange.CyclicInductionMatchingConjugation
import Langlands.BaseChange.CyclicInductionEllipticMultiplication
import Langlands.BaseChange.CyclicInductionEllipticReduction
import Langlands.BaseChange.HoweFactorizationIntegralBasisTransport
import Langlands.BaseChange.AuxiliaryUnramifiedIntegers

/-! # Reduction of spherical matching to multiplication in integral coordinates -/
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.BaseChange

open MeasureTheory JacquetLanglands Unramified IntermediateField
open Langlands.ClassFieldTheory.Local (normSubgroup_eq_of_baseAlgEquiv)
open scoped IntermediateField

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

open private isSatakeCharacter_pullback from Langlands.BaseChange.CyclicInductionFundamentalLemmaUniverse

private local instance {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {K : PadicField.{v} p}
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier] (S : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional (Padic p) S := FiniteDimensional.trans (Padic p) F.Carrier S

/-- Spherical matching for primitive multiplication matrices in integral coordinates. -/
def CyclicInductionMultiplicationMatching : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier] (S : IntermediateField F.Carrier K.Carrier) (m : ℕ),
    let L : PadicField p := ⟨S⟩
    sphericalMatchingAtInducingRank F L m fun _ b γ =>
      IsRegularSemisimple (restrictionEmbedding b (m + 1) γ) ∧
      ∃ (z : K.Carrierˣ) (C : Module.Basis (Fin (m + 1)) S K.Carrier),
        F.Carrier⟮(z : K.Carrier)⟯ = ⊤ ∧
        (∀ y : K.Carrier, y ∈ K.canonicalTopologicalData.Integers ↔
          ∀ i, C.repr y i ∈ L.canonicalTopologicalData.Integers) ∧ γ = multiplicationMatrix C z

/-- These multiplication matrices suffice for the fundamental lemma. -/
def CyclicInductionMultiplicationReductionStatement : Prop :=
  CyclicInductionMultiplicationMatching.{u,v} → CyclicInductionFundamentalLemmaStatement.{u,v}

set_option maxHeartbeats 2400000 in
theorem cyclicInductionMultiplicationReduction :
    CyclicInductionMultiplicationReductionStatement.{u,v} := by
  intro hmatch
  apply cyclicInductionEllipticReduction
  intro p _ F E _ _ _ rH σ d rG hn hcyc hRam hp κ hκ b hb x hx heig B hB φ γ hγ
  obtain ⟨K, _, _, _, _, _, z, hm, hz, hconj⟩ :=
    cyclicInductionEllipticMultiplication F.Carrier E.Carrier σ hcyc b γ hγ
  let : FiniteDimensional F.Carrier K := FiniteDimensional.trans F.Carrier E.Carrier K
  let : Algebra (Padic p) K := Algebra.compHom K (algebraMap (Padic p) F.Carrier)
  let : IsScalarTower (Padic p) F.Carrier K := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower (Padic p) E.Carrier K := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rw [IsScalarTower.algebraMap_apply (Padic p) F.Carrier K,
      IsScalarTower.algebraMap_apply (Padic p) F.Carrier E.Carrier,
      IsScalarTower.algebraMap_apply F.Carrier E.Carrier K]
  let : FiniteDimensional (Padic p) K := FiniteDimensional.trans (Padic p) F.Carrier K
  let A : PadicField p := ⟨K⟩
  have hC : ∃ C : Module.Basis (Fin (rH + 1)) E.Carrier K,
      ∀ y : K, y ∈ A.canonicalTopologicalData.Integers ↔
        ∀ i, C.repr y i ∈ E.canonicalTopologicalData.Integers := by
    rw [← hm]
    exact PadicField.TopologicalData.exists_integralBasis E.canonicalTopologicalData A.canonicalTopologicalData
  obtain ⟨C, hC⟩ := hC
  obtain ⟨g, hg⟩ := hconj C
  apply cyclicInductionMatchingConjugationAtRank p F E b hn κ hκ σ x _ _ _ _ γ g hγ.1
  rw [← hg]
  let j := IsScalarTower.toAlgHom F.Carrier E.Carrier K
  let S : IntermediateField F.Carrier A.Carrier := j.fieldRange
  let : FiniteDimensional (Padic p) S := FiniteDimensional.trans (Padic p) F.Carrier S
  let L : PadicField p := ⟨S⟩
  let : TopologicalSpace L.Carrier := heckeFieldTopology L
  let : ValuativeRel L.Carrier := heckeFieldValuativeRel L
  let : IsNonarchimedeanLocalField L.Carrier := heckeFieldLocalField L
  let : MeasurableSpace (GeneralLinear (rH + 1) L.Carrier) := heckeGeneralLinearMeasurable L _
  let e : E.Carrier ≃ₐ[F.Carrier] L.Carrier := j.equivFieldRange
  let q : L.Carrier ≃ₐ[Padic p] E.Carrier := e.symm.restrictScalars (Padic p)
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
  let f' : GeneralLinear (rH + 1) L.Carrier → ℂ := ⇑(B' φ)
  have htest : f' ∘ c = ⇑(B φ) := by
    funext y
    change (B φ) (padicMatrixFieldEquiv L E q (rH + 1) (c y)) = (B φ) y
    apply congrArg (⇑(B φ) : GeneralLinear (rH + 1) E.Carrier → ℂ)
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    exact q.apply_symm_apply (y i j)
  rw [← htest]
  apply cyclicInductionMatchingUpper p F E L e he he' b hn κ σ x _ _ _ f' _
  rw [hMap]
  apply hmatch p F A S rH σ' d rG hn (hcyc.autCongr e) hRam' hp κ hκ' b' hb' (e x) hx' heig' B' hB' φ
  constructor
  · rw [restrictionEmbedding_upperEquiv, hg, map_mul, map_mul, map_inv, isRegularSemisimple_conj_iff]
    exact hγ.1
  · have heA (a : E.Carrier) : algebraMap L.Carrier K (q.symm a) = algebraMap E.Carrier K a := rfl
    have ht := howeFactorizationIntegralBasisTransport p E L A q.symm heA (rH + 1) C
    exact ⟨z, basisWithEquivalentCoefficients q.symm.toRingEquiv heA C, hz, ht.1.mp hC, ht.2 z⟩

end Langlands.BaseChange
