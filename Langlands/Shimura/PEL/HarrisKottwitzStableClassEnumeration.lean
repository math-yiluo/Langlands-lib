import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar
import Langlands.Shimura.PEL.HarrisKottwitzCompactCentralizerHaar
import Langlands.Shimura.Unitary.SignatureUnitaryClassCode
import Mathlib.Data.Quot

/-! # Assembling Harris stable-class measures from placewise conjugacy data -/

noncomputable section

open NumberField Algebra MeasureTheory MeasureTheory.Measure
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "I" => (E →+* ℝ)
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → M₀)
local notation "r" τ:max => (if τ = C.distinguished then n - 1 else n)
local notation "s" => harrisArchimedeanInvolution n I C.distinguished

/-- Placewise conjugacy by matrices preserving the Harris Hermitian forms
lifts to ordinary real conjugacy by a point of multiplier one. -/
theorem isConj_of_placewise_signatureUnitary {γ δ : G}
    (h : ∀ τ : I, ∃ k : signatureUnitary n (r τ),
      SemiconjBy (k.val : M₀) (pointMatrices D C γ τ) (pointMatrices D C δ τ)) :
    IsConj γ δ := by
  choose k hk using h
  let u : Mˣ := MulEquiv.piUnits.symm fun τ => (k τ).val
  have hu : u.val * s u.val = 1 := funext fun τ =>
    ((signatureAdjoint n (r τ)).mem_unitary_iff (k τ).val).mp (k τ).property
  let e := D.realMatrixEquiv C
  let v : Bˣ := Units.map e.symm.toMonoidHom u
  have hv : e (v : B) = (u : M) := e.apply_symm_apply _
  let w : (AlgebraInvolution.baseChange σ ℝ).unitary := ⟨v, by
    apply ((AlgebraInvolution.baseChange σ ℝ).mem_unitary_iff v).mpr
    apply e.injective
    rw [map_mul, D.realMatrixEquiv_involution C, hv, map_one]
    exact hu⟩
  let q : G := (AlgebraInvolution.baseChange σ ℝ).unitaryInclusion w
  have hq : pointMatrices D C q = (u : M) := hv
  refine isConj_iff.mpr ⟨q, mul_inv_eq_iff_eq_mul.mpr ?_⟩
  apply pointMatrices_injective D C
  simp only [pointMatrices_mul, hq]
  exact funext fun τ => (hk τ).eq

variable (γ : (D.rationalInvolution.Points ℝ))

local notation "S" => {δ : G // IsStablyConjugate D γ δ}

/-- Finite data at each real place suffice for a finite set of ordinary
representatives, provided matching data imply signature-unitary conjugacy. -/
theorem exists_stableClass_representatives_of_placewise_finite
    (T : I → Type) [∀ τ : I, Finite (T τ)] (c : ∀ τ, S → T τ)
    (hc : ∀ (x y : S) τ, c τ x = c τ y →
      ∃ k : signatureUnitary n (r τ),
        SemiconjBy (k.val : M₀) (pointMatrices D C x.val τ) (pointMatrices D C y.val τ)) :
    ∃ (m : ℕ) (g : Fin m → G), (∀ i, IsStablyConjugate D γ (g i)) ∧
      (Pairwise fun i j => ¬ IsConj (g i) (g j)) ∧
      ∀ δ : G, IsStablyConjugate D γ δ → ∃ i, IsConj (g i) δ := by
  let q : Setoid S :=
    ⟨fun x y => IsConj x.val y.val, ⟨fun x => IsConj.refl x.val, IsConj.symm, IsConj.trans⟩⟩
  let p : S → (∀ τ, T τ) := fun x τ => c τ x
  let a : Set.range p → S := fun v => Classical.choose v.property
  have ha (v : Set.range p) : p (a v) = v.val := Classical.choose_spec v.property
  have hq : Function.Surjective (fun v : Set.range p => Quotient.mk q (a v)) := by
    intro x
    let v : Set.range p := ⟨p x.out, ⟨x.out, rfl⟩⟩
    refine ⟨v, (@Quotient.sound _ q _ _ ?_).trans (Quotient.out_eq x)⟩
    exact isConj_of_placewise_signatureUnitary D C (fun τ => hc (a v) x.out τ (congrFun (ha v) τ))
  letI : Finite (Quotient q) := Finite.of_surjective _ hq
  letI : Fintype (Quotient q) := Fintype.ofFinite _
  let e := Fintype.equivFin (Quotient q)
  let g := fun i => (e.symm i).out
  refine ⟨_, fun i => (g i).val, fun i => (g i).property, ?_, ?_⟩
  · intro i j hij hc'
    apply hij
    apply e.symm.injective
    exact Quotient.out_equiv_out.mp hc'
  · intro δ hδ
    let x : S := ⟨δ, hδ⟩
    have hmk : Quotient.mk q (e.symm (e (Quotient.mk q x))).out = Quotient.mk q x := by
      rw [e.symm_apply_apply, Quotient.out_eq]
    have hx := @Quotient.exact _ q _ _ hmk
    exact ⟨e (Quotient.mk q x), hx⟩

variable [Module.Finite ℚ A]

/-- An enumeration of the real classes gives all the measures in the
stable class of a semisimple point, at common density scale one. -/
theorem nonempty_stableClassMeasures_of_representatives
    (μ : Measure G₁) [IsHaarMeasure μ] (hγ : IsSemisimple D C γ)
    (m : ℕ) (g : Fin m → G) (hs : ∀ i, IsStablyConjugate D γ (g i))
    (hd : Pairwise fun i j => ¬ IsConj (g i) (g j))
    (hex : ∀ δ : G, IsStablyConjugate D γ δ → ∃ i, IsConj (g i) δ) :
    Nonempty (StableClassMeasures D C μ γ) := by
  have hm (i : Fin m) : IsSemisimple D C (g i) :=
    isSemisimple_of_isStablyConjugate D C (hs i) hγ
  refine ⟨{
    densityScale := 1
    densityScale_pos := zero_lt_one
    size := m
    representatives := g
    semisimple := hm
    inStableClass := hs
    distinct := hd
    exhaustive := hex
    orbital := fun i =>
      Classical.choice (nonempty_normalized_orbitalMeasures D C μ (g i) (hm i))
    compactForm := fun e => Classical.choice (nonempty_normalized_compactFormMeasure D C γ e) }⟩

theorem exists_stableClass_representatives (hγ : IsSemisimple D C γ) :
    ∃ (m : ℕ) (g : Fin m → G), (∀ i, IsStablyConjugate D γ (g i)) ∧
      (Pairwise fun i j => ¬ IsConj (g i) (g j)) ∧
      ∀ δ : G, IsStablyConjugate D γ δ → ∃ i, IsConj (g i) δ := by
  have hdata (τ : I) : ∃ b : S → (Fin n → Bool), ∀ (x y : S), b x = b y →
      ∃ k : signatureUnitary n (r τ),
        SemiconjBy (k.val : M₀) (pointMatrices D C x.val τ) (pointMatrices D C y.val τ) := by
    let c := multiplier σ γ
    have hsim : (pointMatrixUnitAt D C γ τ : M₀) *
        signatureAdjoint n (r τ) (pointMatrixUnitAt D C γ τ : M₀) =
          algebraMap ℝ M₀ (c : ℝ) :=
      congrFun (pointMatrices_similitude D C γ) τ
    obtain ⟨b, hb⟩ :=
      exists_signatureUnitary_classCode (r τ) (pointMatrixUnitAt D C γ τ) c hsim (hγ τ)
    let X := {z : M₀ˣ //
      z.val * signatureAdjoint n (r τ) z.val = algebraMap ℝ M₀ (c : ℝ) ∧
        IsConj (pointMatrixUnitAt D C γ τ) z}
    let j : S → X := fun x => ⟨pointMatrixUnitAt D C x.val τ, ⟨by
      have h := congrFun (pointMatrices_similitude D C x.val) τ
      rw [← multiplier_eq_of_isStablyConjugate D x.property] at h
      exact h, isConj_pointMatrixUnitAt_of_isStablyConjugate D C x.property τ⟩⟩
    exact ⟨b ∘ j, fun x y h => hb (j x) (j y) h⟩
  choose b hb using hdata
  exact exists_stableClass_representatives_of_placewise_finite D C γ
    (fun _ => Fin n → Bool) b (fun x y τ => hb τ x y)

omit [Module.Finite ℚ A] in
/-- Every semisimple Harris stable class admits the prescribed real and
compact measures, for every ambient Haar measure. -/
def HarrisKottwitzStableClassMeasuresStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∀ μ : Measure G₁, IsHaarMeasure μ →
    ∀ γ : G, IsSemisimple D C γ → Nonempty (StableClassMeasures D C μ γ)

omit [Module.Finite ℚ A] in
theorem harrisKottwitzStableClassMeasures : HarrisKottwitzStableClassMeasuresStatement D C := by
  letI : Module.Finite ℚ A := D.finite_rat
  intro μ hμ γ hγ
  letI : IsHaarMeasure μ := hμ
  obtain ⟨m, g, hs, hd, he⟩ := exists_stableClass_representatives D C γ hγ
  exact nonempty_stableClassMeasures_of_representatives D C γ μ hγ m g hs hd he

end Langlands.Shimura.KottwitzReal
