import Langlands.Analysis.Local.ProductAutomorphismModulus
import Langlands.BaseChange.Unitary.SimilitudeLeviProductBorel
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Haar

/-! # The Borel modulus in similitude Levi product coordinates -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Langlands.GeneralLinear Langlands.HarmonicAnalysis
open scoped NNReal

namespace Langlands.BaseChange.Unitary

section Product

variable {H A : Type*} {ι : Type*} [Fintype ι] {L : ι → Type*}
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A]
  [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)] [∀ i, IsTopologicalGroup (L i)]
  [∀ i, LocallyCompactSpace (L i)] [∀ i, SecondCountableTopology (L i)]
  [∀ i, MeasurableSpace (L i)] [∀ i, BorelSpace (L i)]

/-- The Haar modulus multiplies over the leading coordinates and the last factor. -/
theorem mulEquivHaarChar_eq_productFactors
    (e : (∀ i, L i) × A ≃ₜ* H) (a : H ≃ₜ* H) (b : ∀ i, L i ≃ₜ* L i)
    (c : A ≃ₜ* A) (he : ∀ x, a (e x) = e (fun i => b i (x.1 i), c x.2)) :
    mulEquivHaarChar a = (∏ i, mulEquivHaarChar (b i)) * mulEquivHaarChar c := by
  have : BorelSpace (∀ i, L i) := Pi.borelSpace
  have : BorelSpace ((∀ i, L i) × A) := Prod.borelSpace
  let β : (∀ i, L i) ≃ₜ* (∀ i, L i) :=
    { toMulEquiv := MulEquiv.piCongrRight fun i => (b i).toMulEquiv
      continuous_toFun := continuous_pi fun i => (b i).continuous.comp (continuous_apply i)
      continuous_invFun := continuous_pi fun i => (b i).symm.continuous.comp (continuous_apply i) }
  have hb : mulEquivHaarChar β = ∏ i, mulEquivHaarChar (b i) :=
    mulEquivHaarChar_eq_prod_of_coordinates (ContinuousMulEquiv.refl _) β b (fun _ => rfl)
  let ν : Measure (∀ i, L i) := Measure.haar
  let ρ : Measure A := Measure.haar
  let μ : Measure H := (ν.prod ρ).map e
  have : μ.IsHaarMeasure := e.isHaarMeasure_map (ν.prod ρ)
  have : μ.Regular := inferInstance
  have hβ : Measurable β := β.continuous.measurable
  have hc : Measurable c := c.continuous.measurable
  have : (ρ.map c).IsHaarMeasure := c.isHaarMeasure_map ρ
  have hprod : (mulEquivHaarChar β * mulEquivHaarChar c) •
      (ν.prod ρ).map (Prod.map β c) = ν.prod ρ := by
    rw [← Measure.map_prod_map ν ρ hβ hc, mul_smul, ← Measure.prod_smul_right,
      ← Measure.prod_smul_left, mulEquivHaarChar_smul_map ν β, mulEquivHaarChar_smul_map ρ c]
  have he' : (a : H → H) ∘ e = e ∘ Prod.map β c := funext he
  have heMeas : Measurable (e : (∀ i, L i) × A → H) := e.continuous.measurable
  have haMeas : Measurable (a : H → H) := a.continuous.measurable
  have hscale : (mulEquivHaarChar β * mulEquivHaarChar c) • μ.map a = μ := by
    change (mulEquivHaarChar β * mulEquivHaarChar c) • ((ν.prod ρ).map e).map a = _
    rw [Measure.map_map haMeas heMeas, he',
      ← Measure.map_map heMeas (hβ.prodMap hc),
      ← Measure.map_smul _ heMeas.aemeasurable, hprod]
  rw [← hb, mulEquivHaarChar_eq μ a]
  have hs := Measure.haarScalarFactor_smul (μ.map a) (μ.map a)
    (c := mulEquivHaarChar β * mulEquivHaarChar c)
  rw! [hscale] at hs
  simpa only [Measure.haarScalarFactor_self, smul_eq_mul, mul_one] using hs

end Product

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)
  (B : BlockShape n) (P : StandardLeviShape C.unitary) (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B)

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

local instance modulusMeasurableLinear (k : ℕ) : MeasurableSpace (GeneralLinear k C.M) := borel _
local instance modulusBorelLinear (k : ℕ) : BorelSpace (GeneralLinear k C.M) := ⟨rfl⟩

local instance linearSecondCountableModulus (k : ℕ) :
    SecondCountableTopology (GeneralLinear k C.M) := by
  let (w : C.unitary.W) : SecondCountableTopology (C.unitary.B w) :=
    LocalFieldTopology.secondCountableTopology (C.unitary.B w)
  let : SecondCountableTopology C.M :=
    inferInstanceAs (SecondCountableTopology (∀ w, C.unitary.B w))
  let R := Matrix (Fin k) (Fin k) C.M
  let : SecondCountableTopology R :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → C.M))
  let : SecondCountableTopology Rᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

local instance modulusSecondCountableUnipotent (k : ℕ) :
    SecondCountableTopology (upperUnipotent k C.M) := by
  let := linearSecondCountableModulus C k
  exact TopologicalSpace.Subtype.secondCountableTopology _

local instance modulusLocallyCompactLinear (k : ℕ) : LocallyCompactSpace (GeneralLinear k C.M) := by
  let (w : C.unitary.W) : T2Space (C.unitary.B w) :=
    LocalFieldTopology.t2Space (C.unitary.B w)
  let : T2Space C.M := inferInstanceAs (T2Space (∀ w, C.unitary.B w))
  let : LocallyCompactSpace C.M :=
    inferInstanceAs (LocallyCompactSpace (∀ w, C.unitary.B w))
  let R := Matrix (Fin k) (Fin k) C.M
  let : T1Space R := inferInstanceAs (T1Space (Fin k → Fin k → C.M))
  let : LocallyCompactSpace R :=
    inferInstanceAs (LocallyCompactSpace (Fin k → Fin k → C.M))
  change LocallyCompactSpace Rˣ
  infer_instance

local instance modulusLocallyCompactUnipotent (k : ℕ) : LocallyCompactSpace (upperUnipotent k C.M) :=
  (UpperUnipotent.isClosed (n := k) (R := C.M)).locallyCompactSpace

/-- A diagonal matrix conjugates the upper unitriangular subgroup of its linear block. -/
def linearBlockConj {k : ℕ} (t : C.diagonalBlock k) :
    upperUnipotent k C.M ≃ₜ* upperUnipotent k C.M :=
  normalizerConj _ ⟨t.val, by
    rw [← BlockShape.singletons_unipotentSubgroup]
    exact (BlockShape.singletons k).leviSubgroup_le_normalizer_unipotentSubgroup C.M t.property⟩

/-- Haar modulus of the diagonal conjugation on the linear Borel radical. -/
def linearBlockModulus {k : ℕ} (t : C.diagonalBlock k) : ℝ≥0 :=
  mulEquivHaarChar (C.linearBlockConj t)

private theorem leviBorelConj_coordinates {J : Type*} [Group J] [TopologicalSpace J]
    (e : C.standardLevi P ≃ₜ* (∀ j : LeadingBlock B, GeneralLinear (B.size j.val) C.M) × J)
    (t : C.T) (u : C.leviBorelRadical P) :
    let tL : C.standardLevi P := ⟨t.val, C.torus_le_standardLevi P t.property⟩
    let uL : C.standardLevi P := ⟨u.val, u.property.2⟩
    e ⟨(C.leviBorelConj P t u).val, (C.leviBorelConj P t u).property.2⟩ =
      e tL * e uL * (e tL)⁻¹ := by
  intro tL uL
  change e (tL * uL * tL⁻¹) = _
  rw [map_mul, map_mul, map_inv]

/-- For a middle block, the Levi Borel modulus is the product of the linear
block moduli and the Borel modulus of the smaller similitude group. -/
theorem leviBorelModulusChar_eq_productMiddle (i : MiddleBlock B) [NeZero (B.size i.val)]
    (t : C.T) :
    let p := C.leviTorusEquivMiddle B P hP hB i t
    C.leviBorelModulusChar P t = (∏ j, C.linearBlockModulus (p.1 j)) *
      (C.antidiagonalRank (B.size i.val)).borelModulus p.2 := by
  intro p
  let e := C.leviRadicalEquivMiddle B P hP hB i
  refine mulEquivHaarChar_eq_productFactors e.symm (C.leviBorelConj P t)
    (fun j => C.linearBlockConj (p.1 j)) ((C.antidiagonalRank (B.size i.val)).torusConj p.2) ?_
  intro x
  have hcoord (u : C.leviBorelRadical P) :
      e (C.leviBorelConj P t u) =
        (fun j => C.linearBlockConj (p.1 j) ((e u).1 j),
          (C.antidiagonalRank (B.size i.val)).torusConj p.2 (e u).2) := by
    have h := C.leviBorelConj_coordinates B P (C.leviProductEquivMiddle B P hP hB i) t u
    exact Prod.ext (funext fun j => Subtype.ext (congrArg (fun z => z.1 j) h))
      (Subtype.ext (congrArg Prod.snd h))
  refine e.injective ((hcoord (e.symm x)).trans ?_)
  rw [e.apply_symm_apply, e.apply_symm_apply]

local instance modulusMeasurableUnits : MeasurableSpace Sˣ := borel _
local instance modulusBorelUnits : BorelSpace Sˣ := ⟨rfl⟩
/-- With only the multiplier factor, the Levi Borel modulus is the product
of the linear block moduli. -/
theorem leviBorelModulusChar_eq_productMultiplier (h : IsEmpty (MiddleBlock B)) (t : C.T) :
    let p := C.leviTorusEquivMultiplier B P hP hB h t
    C.leviBorelModulusChar P t = ∏ j, C.linearBlockModulus (p.1 j) := by
  intro p
  let e := C.leviRadicalEquivMultiplier B P hP hB (NeZero.pos n) h
  have hcoord (u : C.leviBorelRadical P) :
      e (C.leviBorelConj P t u) =
        (fun j => C.linearBlockConj (p.1 j) ((e u).1 j), (e u).2) := by
    have he := C.leviBorelConj_coordinates B P (C.leviProductEquivMultiplier B P hP hB h) t u
    exact Prod.ext (funext fun j => Subtype.ext (congrArg (fun z => z.1 j) he))
      (Subsingleton.elim _ _)
  have he (x : _) : C.leviBorelConj P t (e.symm x) =
      e.symm (fun j => C.linearBlockConj (p.1 j) (x.1 j), x.2) := by
    refine e.injective ((hcoord (e.symm x)).trans ?_)
    rw [e.apply_symm_apply, e.apply_symm_apply]
  have H := mulEquivHaarChar_eq_productFactors e.symm (C.leviBorelConj P t)
    (fun j => C.linearBlockConj (p.1 j)) (ContinuousMulEquiv.refl _) he
  simpa only [leviBorelModulusChar, linearBlockModulus, mulEquivHaarChar_refl, mul_one] using H

end SimilitudeModel

end Langlands.BaseChange.Unitary
