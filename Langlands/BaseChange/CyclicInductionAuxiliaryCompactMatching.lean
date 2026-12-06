import Langlands.BaseChange.CyclicInductionAuxiliaryMatchingProof
import Langlands.BaseChange.CyclicInductionDeterminantWindow
import Langlands.BaseChange.SupercuspidalCutoffCoefficient
import Langlands.ClassFieldTheory.Local.NormOrderProof
import Langlands.Representation.Classification.SupercuspidalContragredientProof
import Langlands.Representation.Smooth.Contragredient.LawsProof

/-! # Compactly supported auxiliary matching tests for cyclic induction -/

noncomputable section

namespace Langlands.BaseChange

open Correspondence Langlands.Unramified Langlands.QuotientIntegration
open Langlands.Hecke Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.TraceFormula MeasureTheory
open SupercuspidalCutoff

universe u v uV uW

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Slice

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

private def detOrderSlice (j : ℤ) (f : GeneralLinear n F → ℂ) : GeneralLinear n F → ℂ :=
  fun g => if detOrd g = j then f g else 0

private theorem detOrd_conjugate (x g : GeneralLinear n F) :
    detOrd (x⁻¹ * g * x) = detOrd g := by
  rw [detOrd_mul, detOrd_mul, detOrd_inv]
  omega

private theorem hasVanishingConstantTerms_detOrderSlice {f : GeneralLinear n F → ℂ}
    (hf : HasVanishingConstantTerms f) (j : ℤ) :
    HasVanishingConstantTerms (detOrderSlice j f) := by
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  intro B hB μ hμ
  obtain ⟨hint, hvan⟩ := hf B hB μ hμ
  have hslice (x y : GeneralLinear n F) (z : B.unipotentSubgroup F) :
      detOrderSlice j f (x * z.val * y) =
        (if detOrd (x * y) = j then (1 : ℂ) else 0) * f (x * z.val * y) := by
    have hdet : detOrd z.val = 0 := by
      rw [detOrd, B.determinant_eq_one_of_mem_unipotentSubgroup z.property, Units.val_one,
        LocalFieldData.ord_one]
    have horder : detOrd (x * z.val * y) = detOrd (x * y) := by
      rw [detOrd_mul, detOrd_mul x z.val, hdet, add_zero, detOrd_mul]
    by_cases h : detOrd (x * y) = j <;> simp [detOrderSlice, horder, h]
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · simp only [hslice]
    exact (hint x y).const_mul _
  · change (∫ z : B.unipotentSubgroup F, detOrderSlice j f (x * z.val * y) ∂μ) = 0
    simp only [hslice, integral_const_mul, hvan x y, mul_zero]

private theorem inverseCoefficient_detOrderSlice_cuspidal [T2Space (GeneralLinear n F)]
    (hn : 0 < n) {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : GeneralLinear.IsSupercuspidal π)
    (ℓ : SmoothDual π) (w : V) (j : ℤ) :
    HasVanishingConstantTerms (detOrderSlice j (coeff π ℓ.val w)) := by
  by_cases ht : ∃ t : GeneralLinear n F, detOrd t = j
  · obtain ⟨t, ht⟩ := ht
    let c := cutoffFun π ℓ.val (π t⁻¹ w)
    have hc : HasVanishingConstantTerms c :=
      hasVanishingConstantTerms_cutoff π ℓ.val hn hπ ℓ.property (π t⁻¹ w)
    have hs := hasVanishingConstantTerms_detOrderSlice (hc.comp_mul_left t⁻¹) j
    convert hs using 1
    funext g
    by_cases hg : detOrd g = j
    · have htg : detOrd (t⁻¹ * g) = 0 := by rw [detOrd_mul, detOrd_inv, ht, hg, neg_add_cancel]
      have hwin : t⁻¹ * g ∈ PeriodicWindow.window detOrd n 0 := by
        rw [PeriodicWindow.mem_window, htg]
        exact ⟨le_rfl, by simpa only [zero_add] using Int.natCast_pos.mpr hn⟩
      simp only [detOrderSlice, hg, ite_true, c, cutoffFun, Set.indicator_of_mem hwin]
      rw [coeff_rho, inv_inv, mul_inv_cancel_left]
    · simp [detOrderSlice, hg]
  · have hs : detOrderSlice j (coeff π ℓ.val w) = fun _ => 0 := by
      funext a
      exact ite_eq_right (fun ha => ht ⟨a, ha⟩)
    rw [hs]
    exact hasVanishingConstantTerms_zero

end Slice

section Padic

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ}

private theorem detOrderSlice_of_supercuspidalMatrixCoefficientSpan
    (hn : 0 < n) {f : GeneralLinear n F.Carrier → ℂ}
    (hf : f ∈ supercuspidalMatrixCoefficientSpan.{u, uV} F.Carrier n)
    (hloc : IsLocallyConstant f) (j : ℤ) :
    ∃ φ : SchwartzBruhat (GeneralLinear n F.Carrier),
      (φ : _ → ℂ) = detOrderSlice j f ∧ HasVanishingConstantTerms (φ : _ → ℂ) := by
  have h (g : GeneralLinear n F.Carrier → ℂ)
      (hg : g ∈ supercuspidalMatrixCoefficientSpan.{u, uV} F.Carrier n) :
      HasCompactSupport (detOrderSlice j g) ∧ HasVanishingConstantTerms (detOrderSlice j g) := by
    unfold supercuspidalMatrixCoefficientSpan at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨A, w, ℓ, rfl⟩ := hg
      let π := A.obj.representation
      have hπ := A.property.2
      let π' := smoothContragredient π
      have hπ' : GeneralLinear.IsSupercuspidal π' :=
        GeneralLinear.isSupercuspidal_smoothContragredient F F.canonicalTopologicalData n _ π hπ
      let ℓ' : SmoothDual π' := smoothBidual hπ.1.1 w
      have hcoeff : coeff π' ℓ'.val ℓ = matrixCoefficient π ℓ.val w := by
        funext g
        change smoothDualPairing π' (smoothBidual hπ.1.1 w) (π' g⁻¹ ℓ) = _
        rw [smoothBidual_apply, smoothDualPairing_action, inv_inv]
        rfl
      rw [← hcoeff]
      refine ⟨?_, inverseCoefficient_detOrderSlice_cuspidal hn π' hπ' ℓ' ℓ j⟩
      convert hasCompactSupport_levelSet_coeff π' ℓ'.val hn hπ' ℓ'.property ℓ j using 1
      funext a
      by_cases ha : detOrd a = j <;> simp [detOrderSlice, PeriodicWindow.levelSet, ha]
    | zero =>
      have he : detOrderSlice j (0 : GeneralLinear n F.Carrier → ℂ) = 0 := by
        funext a
        by_cases ha : detOrd a = j <;> simp [detOrderSlice, ha]
      rw [he]
      exact ⟨HasCompactSupport.zero, hasVanishingConstantTerms_zero⟩
    | add f₁ f₂ _ _ hf₁ hf₂ =>
      have he : detOrderSlice j (f₁ + f₂) = fun x => detOrderSlice j f₁ x + detOrderSlice j f₂ x := by
        funext x
        by_cases hx : detOrd x = j <;> simp [detOrderSlice, hx]
      rw [he]
      exact ⟨hf₁.1.add hf₂.1, hf₁.2.add hf₂.2⟩
    | smul a f₁ _ hf₁ =>
      have he : detOrderSlice j (a • f₁) = fun x => a * detOrderSlice j f₁ x := by
        funext x
        by_cases hx : detOrd x = j <;> simp [detOrderSlice, hx]
      rw [he]
      exact ⟨hf₁.1.mul_left, hf₁.2.const_mul a⟩
  obtain ⟨hc, hCT⟩ := h f hf
  have hl : IsLocallyConstant (detOrderSlice j f) :=
    isLocallyConstant_detOrd.comp₂ hloc (fun d c => if d = j then c else 0)
  exact ⟨⟨detOrderSlice j f, hl, hc⟩, rfl, hCT⟩

end Padic

/-- In the unramified cyclic field case the auxiliary tests can have compact support
on the full groups, with vanishing constant terms and a nonzero matching orbital integral. -/
def CyclicInductionAuxiliaryCompactMatchingStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [FiniteDimensional F.Carrier E.Carrier]
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (d m : ℕ),
    IsCyclicAlgebra σ d → 0 < m →
    F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex →
    ∀ (κ : F.Carrierˣ →* Circle), κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
    ∀ (b : Module.Basis (Fin d) F.Carrier E.Carrier) (e₀ : E.Carrier), e₀ ≠ 0 →
      σ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (μG : Measure (GeneralLinear (m * d) F.Carrier)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m E.Carrier)) [μH.IsHaarMeasure],
      ∃ (φ : SchwartzBruhat (GeneralLinear (m * d) F.Carrier))
        (f : SchwartzBruhat (GeneralLinear m E.Carrier)),
        HasVanishingConstantTerms (φ : _ → ℂ) ∧ HasVanishingConstantTerms (f : _ → ℂ) ∧
        (∀ g, φ g ≠ 0 → IsRegularElliptic g) ∧
        (∀ h, f h ≠ 0 → IsRegularElliptic (restrictionEmbedding b m h)) ∧
        AreKappaMatching b κ σ e₀ μG μH φ f ∧
        ∃ γ : GeneralLinear m E.Carrier, IsRegularElliptic (restrictionEmbedding b m γ) ∧
          ∃ (μT : Measure (glCentralizer γ)) (_ : μT.IsHaarMeasure)
            (_ : μT.IsMulRightInvariant) (ν : Measure (LeftQuotient (glCentralizer γ))),
            IsCompatible (glCentralizer γ) μH μT ν ∧ orbitalIntegral γ ν f ≠ 0

set_option maxHeartbeats 850000 in
/-- Keep the determinant slices through a point with nonzero orbital integral. The norm
on determinants identifies the two slices under the restriction embedding. -/
theorem cyclicInductionAuxiliaryCompactMatching :
    CyclicInductionAuxiliaryCompactMatchingStatement.{u, v} := by
  classical
  intro p _ F E _ _ _ σ d m hσ hm he κ hκ b e₀ he₀ hEig μG _ μH _
  let χ : SmoothUnitaryCharacter F.Carrierˣ :=
    ⟨1, IsLocallyConstant.const 1⟩
  obtain ⟨φ₀, f₀, hφ₀, hf₀, hφell, hfell, hmatch, γ, hγ, μT, hT, hTR, ν, hν, hne⟩ :=
    cyclicInductionAuxiliaryMatching.{u, v, 0, 0} p F E σ d m hσ hm he.symm κ hκ
      b e₀ he₀ hEig χ μG μH
  have hd : 0 < d := hσ.2.1 ▸ Module.finrank_pos
  let jH := detOrd γ
  let jG := detOrd (restrictionEmbedding b m γ)
  obtain ⟨φ, hφ, hφCT⟩ :=
    detOrderSlice_of_supercuspidalMatrixCoefficientSpan F (Nat.mul_pos hm hd) hφ₀.1 hφ₀.2.1 jG
  obtain ⟨f, hf, hfCT⟩ :=
    detOrderSlice_of_supercuspidalMatrixCoefficientSpan E hm hf₀.1 hf₀.2.1 jH
  have hdet (y : GeneralLinear m E.Carrier) :
      detOrd (restrictionEmbedding b m y) = (d : ℤ) * detOrd y := by
    change F.canonicalTopologicalData.ord
        (GeneralLinear.determinant (restrictionEmbedding b m y) : F.Carrier) =
      (d : ℤ) * E.canonicalTopologicalData.ord (GeneralLinear.determinant y : E.Carrier)
    rw [determinant_restrictionEmbedding, LocalClassField.ord_normUnits_of_unramified F E
      F.canonicalTopologicalData E.canonicalTopologicalData he, hσ.2.1]
  have hslice (y : GeneralLinear m E.Carrier) :
      detOrd (restrictionEmbedding b m y) = jG ↔ detOrd y = jH := by
    rw [show jG = (d : ℤ) * jH from hdet γ, hdet]
    exact mul_right_inj' (show (d : ℤ) ≠ 0 by exact_mod_cast hd.ne')
  have hφconj (y : GeneralLinear m E.Carrier) (x : GeneralLinear (m * d) F.Carrier) :
      φ (x⁻¹ * restrictionEmbedding b m y * x) =
        (if detOrd y = jH then (1 : ℂ) else 0) *
          φ₀ (x⁻¹ * restrictionEmbedding b m y * x) := by
    rw [hφ, detOrderSlice, detOrd_conjugate]
    by_cases h : detOrd y = jH <;> simp [h, hslice]
  have hfconj (y x : GeneralLinear m E.Carrier) :
      f (x⁻¹ * y * x) =
        (if detOrd y = jH then (1 : ℂ) else 0) * f₀ (x⁻¹ * y * x) := by
    rw [hf, detOrderSlice, detOrd_conjugate]
    split <;> simp
  refine ⟨φ, f, hφCT, hfCT, fun g hg => hφell g ?_, fun h hh => hfell h ?_, ?_,
    γ, hγ, μT, hT, hTR, ν, hν, ?_⟩
  · contrapose hg
    rw [hφ]
    simp [detOrderSlice, hg]
  · contrapose hh
    rw [hf]
    simp [detOrderSlice, hh]
  · intro y hy μTH _ _ μTG _ _ νH νG hνH hνG hμ
    rw [kappaOrbitalIntegral_congr_conj_mul κ _ νG _ φ₀ φ (hφconj y),
      orbitalIntegral_congr_conj_mul y νH _ f₀ f (hfconj y), mul_left_comm,
      hmatch y hy μTH μTG νH νG hνH hνG hμ]
  · rw [orbitalIntegral_congr_conj_mul γ ν _ f₀ f (hfconj γ)]
    simpa [jH] using hne

end Langlands.BaseChange
