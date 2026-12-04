import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentZetaKernelIntegration
import Langlands.Representation.GodementJacquet.SimpleAlgebra.SimpleZetaGroupData
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicIwasawaProof
import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Representation.MatrixCoefficient.LawsProof

/-! # Matched zeta expansion for normalized idempotent induction -/

noncomputable section

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure Filter Set _root_.Topology
open Langlands.HarmonicAnalysis Langlands.LocalField Langlands.CentralSimple Langlands.Induction
open Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
open Langlands.Automorphic.DivisionHeckeClass Langlands.RankinSelberg
open scoped NNReal ENNReal TensorProduct

universe u uV

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F]
variable {B : Type u} [Ring B] [Algebra F B] [FiniteDimensional F B]
variable [TopologicalSpace B] [IsModuleTopology F B] [MeasurableSpace B] [BorelSpace B]
variable [Algebra.IsCentral F B] [IsSimpleRing B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]

omit [BorelSpace Bˣ] in
private theorem eventually_integrable_orientedBlock (q : ℕ) (ψ : UnitaryAdditiveCharacter F)
    (μ : AdditiveHaarMeasure B) (ν : Measure Bˣ) (G : RatFunc ℂ) (f : Bˣ → ℂ)
    (hf : ∀ Φ, HasUnitZetaPair F q ψ μ ν G Φ f) (dual : Bool) (Φ : SchwartzBruhat B) :
    ∀ᶠ s in zetaRightHalfPlane, Integrable (fun g : Bˣ => Φ g.val *
      (f (if dual then g⁻¹ else g) *
        (reducedNormAbs (F := F) g : ℂ) ^ (s + simpleZetaShift (reducedDegree F B)))) ν := by
  cases dual
  · obtain ⟨_, _, h, _, _⟩ := hf Φ
    apply h.1.mono
    intro s hs
    change Integrable (fun g : Bˣ => Φ g.val * f g *
      (reducedNormAbs (F := F) g : ℂ) ^ (s + simpleZetaShift (reducedDegree F B))) ν at hs
    change Integrable (fun g : Bˣ => Φ g.val * (f g *
      (reducedNormAbs (F := F) g : ℂ) ^ (s + simpleZetaShift (reducedDegree F B)))) ν
    simpa only [mul_assoc] using hs
  · obtain ⟨Ψ, rfl⟩ := simpleFourierSB_surjective ψ μ Φ
    obtain ⟨_, _, _, h, _⟩ := hf Ψ
    apply h.1.mono
    intro s hs
    change Integrable (fun g : Bˣ => simpleFourierSB ψ μ Ψ g.val * f g⁻¹ *
      (reducedNormAbs (F := F) g : ℂ) ^ (s + simpleZetaShift (reducedDegree F B))) ν at hs
    change Integrable (fun g : Bˣ => simpleFourierSB ψ μ Ψ g.val * (f g⁻¹ *
      (reducedNormAbs (F := F) g : ℂ) ^ (s + simpleZetaShift (reducedDegree F B)))) ν
    simpa only [mul_assoc] using hs

variable {e : B} (he : IsIdempotentElem e)
variable [TopologicalSpace he.Corner] [IsModuleTopology F he.Corner] [MeasurableSpace he.Corner] [BorelSpace he.Corner]
variable [TopologicalSpace he.one_sub.Corner] [IsModuleTopology F he.one_sub.Corner]
  [MeasurableSpace he.one_sub.Corner] [BorelSpace he.one_sub.Corner]
variable [Algebra.IsCentral F he.Corner] [IsSimpleRing he.Corner]
variable [Algebra.IsCentral F he.one_sub.Corner] [IsSimpleRing he.one_sub.Corner]
variable [MeasurableSpace (he.Corner)ˣ] [BorelSpace (he.Corner)ˣ]
variable [MeasurableSpace (he.one_sub.Corner)ˣ] [BorelSpace (he.one_sub.Corner)ˣ]
variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
variable (σ₁ : Representation ℂ (he.Corner)ˣ V₁) (σ₂ : Representation ℂ (he.one_sub.Corner)ˣ V₂)

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e
local notation "BlockUnits[" h "]" => (IsIdempotentElem.Corner h)ˣ × (IsIdempotentElem.Corner (IsIdempotentElem.one_sub h))ˣ
local notation "Chart[" K "," h "]" => (K × K) × (BlockUnits[h] × Upper)
local notation "τ" => idempotentInducingRepresentation F he σ₁ σ₂
local notation "π" => idempotentInduced F he σ₁ σ₂
local notation "σ" => cornerTensorRepresentation he σ₁ σ₂

set_option maxHeartbeats 1600000 in
/-- The two zeta integrals of a smooth coefficient of the idempotent induction have
matched data, with a nonzero gamma factor common to all tests and coefficient vectors. -/
theorem exists_unitZetaPair_idempotentInduced {q : ℕ} (hq : 1 < q) (ψ : UnitaryAdditiveCharacter F)
    (μ : AdditiveHaarMeasure B) (μ₁ : AdditiveHaarMeasure he.Corner)
    (μ₂ : AdditiveHaarMeasure he.one_sub.Corner)
    (νG : Measure Bˣ) [νG.IsHaarMeasure]
    (ν₁ : Measure (he.Corner)ˣ) [ν₁.IsHaarMeasure]
    (ν₂ : Measure (he.one_sub.Corner)ˣ) [ν₂.IsHaarMeasure]
    (G₁ G₂ : RatFunc ℂ) (hG₁ : G₁ ≠ 0) (hG₂ : G₂ ≠ 0)
    (hσ₁ : IsAdmissible σ₁) (hσ₂ : IsAdmissible σ₂)
    (hn : reducedDegree F B = reducedDegree F he.Corner + reducedDegree F he.one_sub.Corner)
    (h₁ : ∀ (T : SchwartzBruhat he.Corner) (ℓ : SmoothDual σ₁) (w : V₁),
      HasUnitZetaPair F q ψ μ₁ ν₁ G₁ T (fun g => smoothDualPairing σ₁ ℓ (σ₁ g w)))
    (h₂ : ∀ (T : SchwartzBruhat he.one_sub.Corner) (ℓ : SmoothDual σ₂) (w : V₂),
      HasUnitZetaPair F q ψ μ₂ ν₂ G₂ T (fun g => smoothDualPairing σ₂ ℓ (σ₂ g w))) :
    ∃ G : RatFunc ℂ, G ≠ 0 ∧ ∀ (Φ : SchwartzBruhat B) (ℓ : SmoothDual π)
      (v : SmoothFunctions (parabolicUnits F he) τ),
      HasUnitZetaPair F q ψ μ νG G Φ (fun g => smoothDualPairing π ℓ (π g v)) := by
  classical
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  let : IsTopologicalGroup Bˣ := isTopologicalGroup_units F (B := B)
  let : T2Space B := t2Space_of_finiteDimensional F B
  let : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional F B
  let : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional F B
  let : LocallyCompactSpace Bˣ := locallyCompactSpace_units F (B := B)
  let : T2Space Bˣ := (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)).isEmbedding.t2Space
  let : SecondCountableTopology Bˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)).isEmbedding.secondCountableTopology
  let : IsSemisimpleRing B := IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr (IsArtinianRing.of_finite F B)
  let : T2Space he.Corner := t2Space_of_finiteDimensional F he.Corner
  let : T2Space he.one_sub.Corner := t2Space_of_finiteDimensional F he.one_sub.Corner
  let : IsTopologicalRing he.Corner := IsModuleTopology.isTopologicalRing F he.Corner
  let : IsTopologicalRing he.one_sub.Corner := IsModuleTopology.isTopologicalRing F he.one_sub.Corner
  let : IsTopologicalGroup (he.Corner)ˣ := isTopologicalGroup_units F (B := he.Corner)
  let : IsTopologicalGroup (he.one_sub.Corner)ˣ := isTopologicalGroup_units F (B := he.one_sub.Corner)
  let : LocallyCompactSpace (he.Corner)ˣ := locallyCompactSpace_units F (B := he.Corner)
  let : LocallyCompactSpace (he.one_sub.Corner)ˣ := locallyCompactSpace_units F (B := he.one_sub.Corner)
  let : SecondCountableTopology he.Corner := secondCountableTopology_of_finiteDimensional F he.Corner
  let : SecondCountableTopology he.one_sub.Corner := secondCountableTopology_of_finiteDimensional F he.one_sub.Corner
  let : SecondCountableTopology (he.Corner)ˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := he.Corner)).isEmbedding.secondCountableTopology
  let : SecondCountableTopology (he.one_sub.Corner)ˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := he.one_sub.Corner)).isEmbedding.secondCountableTopology
  let : νG.IsInvInvariant := isInvInvariant_simpleUnits F νG
  let : ν₁.IsInvInvariant := isInvInvariant_simpleUnits F ν₁
  let : ν₂.IsInvInvariant := isInvInvariant_simpleUnits F ν₂
  let : MeasurableSpace Leviˣ := borel _
  let : BorelSpace Leviˣ := ⟨rfl⟩
  let : IsTopologicalAddGroup Upper := IsModuleTopology.isTopologicalAddGroup F Upper
  let : LocallyCompactSpace Upper := locallyCompactSpace_of_finiteDimensional F Upper
  let : SecondCountableTopology Upper := secondCountableTopology_of_finiteDimensional F Upper
  let ν : Measure Upper := addHaar
  let : SFinite ν := inferInstance
  obtain ⟨K, hK, hPK⟩ := idempotentParabolicIwasawa F B e he
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : SecondCountableTopology K := (IsEmbedding.subtypeVal (p := fun g => g ∈ K)).secondCountableTopology
  let νK := νG.comap (K.toSubgroup.subtype : K →* Bˣ)
  let : νK.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance)
    (f := K.toSubgroup.subtype) νG K.isOpen.isOpenEmbedding_subtypeVal
  let : IsFiniteMeasure νK := ⟨isCompact_univ.measure_lt_top⟩
  let : νK.IsMulRightInvariant := Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace νK
  let νD := ν₁.prod ν₂
  let νKK := νK.prod νK
  let ρ := νKK.prod (νD.prod ν)
  have hPK' (g : Bˣ) : ∃ (p : parabolicUnits F he) (k : K), g = p.val * k.val := by
    obtain ⟨p, hp, k, hk, hg⟩ := hPK g
    exact ⟨⟨p, hp⟩, ⟨k, hk⟩, hg⟩
  obtain ⟨cI, hcI, hcItop, hMap, hMapD⟩ := exists_zetaIwasawaChartMeasure F he K hK hPK νG ν₁ ν₂ ν
  obtain ⟨c, hc, hMarg⟩ := exists_matchedParabolicMarginals F he ψ μ μ₁ μ₂ ν
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hC : RatFunc.C (c : ℂ) ≠ 0 := fun h => hc' (RatFunc.C_injective (h.trans (map_zero _).symm))
  refine ⟨RatFunc.C (c : ℂ) * (G₁ * G₂), mul_ne_zero hC (mul_ne_zero hG₁ hG₂), ?_⟩
  intro Φ ℓ v
  obtain ⟨D, hD, hKernel⟩ := hasCompactIdempotentZetaKernel F he σ₁ σ₂ K νG νK hK hPK' hσ₁.1 hσ₂.1 ℓ
  let kernelAt (k : K × K) := D k.1
  let V (k : K × K) := eval (parabolicUnits F he) τ v k.2.val
  have hL : IsLocallyConstant kernelAt := hD.comp_continuous continuous_fst
  have hV : IsLocallyConstant V :=
    (eval_isLocallyConstant _ _ v).comp_continuous (continuous_subtype_val.comp continuous_snd)
  obtain ⟨N, ω, ℓ₁, ℓ₂, w₁, w₂, hω⟩ := exists_cornerTensorCompactExpansion F he σ₁ σ₂ hσ₁ hσ₂ kernelAt V hL hV
  let f₁ (i : Fin N) (g : (he.Corner)ˣ) := smoothDualPairing σ₁ (ℓ₁ i) (σ₁ g (w₁ i))
  let f₂ (i : Fin N) (g : (he.one_sub.Corner)ˣ) := smoothDualPairing σ₂ (ℓ₂ i) (σ₂ g (w₂ i))
  have hPair (p : K × K) (a : BlockUnits[he]) : zetaCompactPairing F he K σ₁ σ₂ D v p a =
      ∑ i, ω i p * (f₁ i a.1 * f₂ i a.2) := hω p a.1 a.2
  have hPairCont : Continuous (fun x : (K × K) × BlockUnits[he] =>
      zetaCompactPairing F he K σ₁ σ₂ D v x.1 x.2) := by
    simp only [hPair]
    refine continuous_finsetSum _ fun i _ => ((ω i).continuous.comp continuous_fst).mul ?_
    have h₁' : Continuous (f₁ i) := (matrixCoefficient_isLocallyConstant σ₁ (smoothDualPairing σ₁ (ℓ₁ i)) (w₁ i) (hσ₁.1 (w₁ i))).continuous
    have h₂' : Continuous (f₂ i) := (matrixCoefficient_isLocallyConstant σ₂ (smoothDualPairing σ₂ (ℓ₂ i)) (w₂ i) (hσ₂.1 (w₂ i))).continuous
    exact (h₁'.comp (continuous_fst.comp continuous_snd)).mul (h₂'.comp (continuous_snd.comp continuous_snd))
  let a (k : K × K) : Bˣ := k.1.val⁻¹
  let b (k : K × K) : Bˣ := k.2.val
  have ha : Continuous a := (continuous_subtype_val.comp continuous_fst).inv
  have hb : Continuous b := continuous_subtype_val.comp continuous_snd
  obtain ⟨L, χ, p₀, hχ⟩ := exists_simpleZetaTranslate_expansion Φ a b ha hb
  let T (l : Fin L) := simpleZetaTranslate Φ (a (p₀ l)) (b (p₀ l))
  let Ψ (dual : Bool) := if dual then simpleFourierSB ψ μ Φ else Φ
  let Td (dual : Bool) (l : Fin L) := if dual then simpleFourierSB ψ μ (T l) else T l
  have hT (p : K × K) : simpleZetaTranslate Φ (a p) (b p) = ∑ l, χ l p • T l := by
    ext y
    simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] using hχ p y
  have hTd (p : K × K) (y : B) : simpleZetaTranslate (Ψ true) p.2.val⁻¹ p.1.val y =
      ∑ l, χ l p * Td true l y := by
    have H := simpleFourierSB_translate F ψ μ K hK Φ p.1⁻¹ p.2
    change simpleFourierSB ψ μ (simpleZetaTranslate Φ (a p) (b p)) = _ at H
    rw [hT, _root_.map_sum] at H
    have H' := congrArg (fun t : SchwartzBruhat B => t y) H.symm
    change simpleZetaTranslate (simpleFourierSB ψ μ Φ) (p.2.val)⁻¹ p.1.val y =
      (∑ l, simpleFourierSB ψ μ (χ l p • T l)) y at H'
    simpa only [Ψ, Td, ite_true, inv_inv, map_smul, Submodule.coe_sum, Finset.sum_apply,
      Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] using H'
  choose n α β hForward hDual using (fun l : Fin L => hMarg (T l))
  let αd (dual : Bool) (l : Fin L) (j : Fin (n l)) := if dual then simpleFourierSB ψ μ₁ (α l j) else α l j
  let βd (dual : Bool) (l : Fin L) (j : Fin (n l)) := if dual then simpleFourierSB ψ μ₂ (β l j) else β l j
  let cd (dual : Bool) : ℂ := if dual then (c : ℂ) else 1
  let U (dual : Bool) (l : Fin L) := zetaTriangularTest F he (Td dual l)
  have hU (dual : Bool) (l : Fin L) (g : (he.Corner)ˣ) (h : (he.one_sub.Corner)ˣ) :
      (∫ z, U dual l ((g.val, h.val), z) ∂ν) =
        cd dual * ∑ j, αd dual l j g.val * βd dual l j h.val := by
    change (∫ z, zetaTriangularTest F he (Td dual l) ((g.val, h.val), z) ∂ν) = _
    rw [integral_zetaTriangularTest]
    cases dual
    · simpa only [Td, cd, αd, βd, Bool.false_eq_true, ite_false, one_mul] using hForward l g.val h.val
    · exact hDual l g.val h.val
  let b₁ (dual : Bool) (i : Fin N) (s : ℂ) (g : (he.Corner)ˣ) :=
    f₁ i (if dual then g⁻¹ else g) * (reducedNormAbs (F := F) g : ℂ) ^
      (s + simpleZetaShift (reducedDegree F he.Corner))
  let b₂ (dual : Bool) (i : Fin N) (s : ℂ) (g : (he.one_sub.Corner)ˣ) :=
    f₂ i (if dual then g⁻¹ else g) * (reducedNormAbs (F := F) g : ℂ) ^
      (s + simpleZetaShift (reducedDegree F he.one_sub.Corner))
  have hb₁ (dual : Bool) (i : Fin N) (t : SchwartzBruhat he.Corner) : ∀ᶠ s in zetaRightHalfPlane,
      Integrable (fun g => t g.val * b₁ dual i s g) ν₁ :=
    eventually_integrable_orientedBlock F q ψ μ₁ ν₁ G₁ (f₁ i) (fun t => h₁ t (ℓ₁ i) (w₁ i)) dual t
  have hb₂ (dual : Bool) (i : Fin N) (t : SchwartzBruhat he.one_sub.Corner) : ∀ᶠ s in zetaRightHalfPlane,
      Integrable (fun g => t g.val * b₂ dual i s g) ν₂ :=
    eventually_integrable_orientedBlock F q ψ μ₂ ν₂ G₂ (f₂ i) (fun t => h₂ t (ℓ₂ i) (w₂ i)) dual t
  let I (dual : Bool) (l : Fin L) (i : Fin N) (s : ℂ) (p : BlockUnits[he] × Upper) :=
    U dual l ((p.1.1.val, p.1.2.val), p.2) * (b₁ dual i s p.1.1 * b₂ dual i s p.1.2)
  let χw (l : Fin L) (i : Fin N) (p : K × K) := χ l p * ω i p
  have hχw (l : Fin L) (i : Fin N) : Integrable (χw l i) νKK :=
    ((χ l).continuous.mul (ω i).continuous).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  let J (dual : Bool) (s : ℂ) (p : Chart[K, he]) :=
    zetaCompactTriangularIntegrand F he K σ₁ σ₂ D v dual (Ψ dual) p * zetaShiftedCornerWeight F he s p.2.1
  have hJ (dual : Bool) (s : ℂ) : J dual s = fun p => ∑ l, ∑ i, χw l i p.1 * I dual l i s p.2 := by
    funext p
    let y := zetaTriangularValue F he p.2.1 p.2.2
    have hU' (l : Fin L) : U dual l ((p.2.1.1.val, p.2.1.2.val), p.2.2) = Td dual l y := by
      change zetaTriangularTest F he (Td dual l) ((p.2.1.1.val, p.2.1.2.val), p.2.2) = _
      rw [zetaTriangularTest_apply]
      rfl
    have hJ' : zetaCompactTriangularIntegrand F he K σ₁ σ₂ D v dual (Ψ dual) p =
        (∑ l, χ l p.1 * U dual l ((p.2.1.1.val, p.2.1.2.val), p.2.2)) *
          ∑ i, ω i p.1 * (f₁ i ((if dual then p.2.1⁻¹ else p.2.1).1) *
             f₂ i ((if dual then p.2.1⁻¹ else p.2.1).2)) := by
      simp only [hU']
      cases dual
      · change simpleZetaTranslate Φ (a p.1) (b p.1) y * zetaCompactPairing F he K σ₁ σ₂ D v p.1 p.2.1 = _
        rw [hχ, hPair]
        rfl
      · change simpleZetaTranslate (Ψ true) p.1.2.val⁻¹ p.1.1.val y *
          zetaCompactPairing F he K σ₁ σ₂ D v p.1 p.2.1⁻¹ = _
        rw [hTd, hPair]
        rfl
    change zetaCompactTriangularIntegrand F he K σ₁ σ₂ D v dual (Ψ dual) p * _ = _
    simp only [hJ', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    cases dual <;> simp only [χw, I, b₁, b₂, zetaShiftedCornerWeight, Bool.false_eq_true, ite_false,
      ite_true, Prod.fst_inv, Prod.snd_inv] <;> ring
  let A (dual : Bool) (l : Fin L) (i : Fin N) (j : Fin (n l)) (s : ℂ) :=
    ∫ g, αd dual l j g.val * b₁ dual i s g ∂ν₁
  let Bint (dual : Bool) (l : Fin L) (i : Fin N) (j : Fin (n l)) (s : ℂ) :=
    ∫ g, βd dual l j g.val * b₂ dual i s g ∂ν₂
  have hChart (dual : Bool) : ∀ᶠ s in zetaRightHalfPlane, Integrable (J dual s) ρ ∧
      (∫ p, J dual s p ∂ρ) = cd dual * ∑ l, ∑ i, (∫ p, χw l i p ∂νKK) *
        ∑ j, A dual l i j s * Bint dual l i j s := by
    have hI : ∀ᶠ s in zetaRightHalfPlane, ∀ l i, Integrable (I dual l i s) (νD.prod ν) :=
      eventually_all.mpr fun l => eventually_all.mpr fun i =>
        eventually_integrable_schwartzProduct ν₁ ν₂ ν Units.val Units.val zetaRightHalfPlane
          (b₁ dual i) (b₂ dual i) (hb₁ dual i) (hb₂ dual i) (U dual l)
    have hA : ∀ᶠ s in zetaRightHalfPlane, ∀ l i j, Integrable (fun g => αd dual l j g.val * b₁ dual i s g) ν₁ :=
      eventually_all.mpr fun l => eventually_all.mpr fun i => eventually_all.mpr fun j => hb₁ dual i (αd dual l j)
    have hB : ∀ᶠ s in zetaRightHalfPlane, ∀ l i j, Integrable (fun g => βd dual l j g.val * b₂ dual i s g) ν₂ :=
      eventually_all.mpr fun l => eventually_all.mpr fun i => eventually_all.mpr fun j => hb₂ dual i (βd dual l j)
    filter_upwards [hI, hA, hB] with s hI hA hB
    rw [hJ]
    have hProd (l : Fin L) (i : Fin N) : Integrable (fun p : Chart[K, he] => χw l i p.1 * I dual l i s p.2) ρ :=
      (hχw l i).smul_prod (hI l i)
    have hi (l : Fin L) (i : Fin N) : (∫ p, I dual l i s p ∂νD.prod ν) =
        cd dual * ∑ j, A dual l i j s * Bint dual l i j s :=
      integral_schwartzProduct_marginal ν₁ ν₂ ν Units.val Units.val (b₁ dual i s) (b₂ dual i s)
        (U dual l) (hI l i) (αd dual l) (βd dual l) (cd dual) (hU dual l) (hA l i) (hB l i)
    have hOuter (l : Fin L) : Integrable (fun p : Chart[K, he] => ∑ i, χw l i p.1 * I dual l i s p.2) ρ :=
      integrable_finsetSum _ (fun i _ => hProd l i)
    refine ⟨integrable_finsetSum _ (fun l _ => hOuter l), ?_⟩
    change (∫ p : Chart[K, he], ∑ l, ∑ i, χw l i p.1 * I dual l i s p.2 ∂ρ) = _
    rw [integral_finsetSum _ (fun l _ => hOuter l), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [integral_finsetSum _ (fun i _ => hProd l i), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = (∫ p, χw l i p ∂νKK) * (∫ q, I dual l i s q ∂νD.prod ν) :=
        integral_prod_mul (μ := νKK) (ν := νD.prod ν) (χw l i) (I dual l i s)
      _ = _ := by rw [hi l i]; ring
  let Index := Σ l : Fin L, Fin N × Fin (n l)
  let weight (i : Index) := (cI.toReal : ℂ)⁻¹ * (∫ p, χw i.1 i.2.1 p ∂νKK)
  let f (g : Bˣ) := smoothDualPairing π ℓ (π g v)
  let Z (dual : Bool) (s : ℂ) := shiftedUnitZetaIntegrand F (Ψ dual)
    (fun g => f (if dual then g⁻¹ else g)) s
  have hExpand (dual : Bool) : ∀ᶠ s in zetaRightHalfPlane, Integrable (Z dual s) νG ∧
      (∫ g, Z dual s g ∂νG) = cd dual * ∑ i : Index, weight i *
        (A dual i.1 i.2.1 i.2.2 s * Bint dual i.1 i.2.1 i.2.2 s) := by
    filter_upwards [hChart dual] with s hs
    have hM : ρ.map (if dual then zetaIwasawaDualPoint F he K else zetaIwasawaPoint F he K) = cI • νK.prod νG := by
      cases dual
      · exact hMap
      · exact hMapD
    have H := integrable_integral_zetaCompactKernel F he K σ₁ σ₂ D v μ.measure hK νG νK νD ν cI hcI hcItop
      hD hPairCont hn dual (Ψ dual) s ℓ hKernel hM hs.1
    change Integrable (Z dual s) νG ∧ (∫ g, Z dual s g ∂νG) = _ at H
    refine ⟨H.1, ?_⟩
    rw [H.2]
    change (cI.toReal : ℂ)⁻¹ * (∫ p, J dual s p ∂ρ) = _
    rw [hs.2, Fintype.sum_sigma, mul_left_comm ((cI.toReal : ℂ)⁻¹) (cd dual), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, Finset.mul_sum]
  have hBlock₁ (i : Index) := h₁ (α i.1 i.2.2) (ℓ₁ i.2.1) (w₁ i.2.1)
  have hBlock₂ (i : Index) := h₂ (β i.1 i.2.2) (ℓ₂ i.2.1) (w₂ i.2.1)
  choose R₁ D₁ hR₁ hD₁ hG₁' using hBlock₁
  choose R₂ D₂ hR₂ hD₂ hG₂' using hBlock₂
  obtain ⟨H₁, H₂, HG⟩ := matchedZetaContinuations hq weight (c : ℂ)
    (fun i => A false i.1 i.2.1 i.2.2) (fun i => Bint false i.1 i.2.1 i.2.2)
    (fun i => A true i.1 i.2.1 i.2.2) (fun i => Bint true i.1 i.2.1 i.2.2)
    R₁ R₂ D₁ D₂ G₁ G₂
    (fun i => by simpa only [A, αd, b₁, Bool.false_eq_true, ite_false, shiftedUnitZetaIntegrand, mul_assoc] using (hR₁ i).2)
    (fun i => by simpa only [Bint, βd, b₂, Bool.false_eq_true, ite_false, shiftedUnitZetaIntegrand, mul_assoc] using (hR₂ i).2)
    (fun i => by simpa only [A, αd, b₁, ite_true, shiftedUnitZetaIntegrand, mul_assoc] using (hD₁ i).2)
    (fun i => by simpa only [Bint, βd, b₂, ite_true, shiftedUnitZetaIntegrand, mul_assoc] using (hD₂ i).2)
    hG₁' hG₂'
  refine ⟨_, _, ⟨(hExpand false).mono (fun _ h => h.1), ?_⟩,
    ⟨(hExpand true).mono (fun _ h => h.1), ?_⟩, HG⟩
  · apply rationalContinuation_of_eventuallyEq _ H₁
    apply (hExpand false).mono
    intro s hs
    change (∫ g, Z false s g ∂νG) = _
    have h := hs.2
    simpa only [cd, Bool.false_eq_true, ite_false, one_mul] using h
  · exact rationalContinuation_of_eventuallyEq ((hExpand true).mono (fun _ h => h.2)) H₂

end Langlands.GodementJacquet.SimpleAlgebra
