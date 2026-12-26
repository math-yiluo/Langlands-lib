import Langlands.Endoscopy.GenericIntertwining.EvenResidualTorus
import Langlands.Endoscopy.GenericIntertwining.EvenBlockGeometryProof
import Langlands.Endoscopy.GenericIntertwining.EvenDiscriminantProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalResidualDiagonalProof
import Langlands.Endoscopy.GenericIntertwining.EvenResidualDiagonalProof
import Langlands.Endoscopy.GenericIntertwining.SplitBCTorusProof
import Langlands.Endoscopy.Parameter.ParityMatrix
import Langlands.Endoscopy.GenericIntertwining.SplitBCBlockParameterProof

/-! # Signed torus values for the residual even orthogonal parameter -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter ArtinBlocks GLBlocks
open EvenOrthogonal.MatrixModel _root_.Langlands.Endoscopy.Classification
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open scoped Langlands.PadicField.CanonicalLocalField Classical

universe u

namespace EvenBlocks
open _root_.Matrix

variable {m n : ℕ}

private def Spectrum (A : ComplexGL m) (e : ℂˣ) : Prop :=
  A.val.det = e.val ∧ A.val.charpoly = A.inv.charpoly

open private charpoly_conj from
  Langlands.Endoscopy.GenericIntertwining.SplitBCBlockParameterProof

private lemma spectrum_conj {A : ComplexGL m} {e : ℂˣ} (S : ComplexGL m) (h : Spectrum A e) :
    Spectrum (S * A * S⁻¹) e := by
  constructor
  · rw [Units.val_mul, Units.val_mul, det_units_conj, h.1]
  · change _ = ((S * A * S⁻¹)⁻¹).val.charpoly
    rw [show (S * A * S⁻¹)⁻¹ = S * A⁻¹ * S⁻¹ by group, charpoly_conj, charpoly_conj]
    exact h.2

private lemma spectrum_of_parity {Γ : Type u} [Group Γ] (ρ : Γ →* ComplexGL m) (χ : Γ →* ℂˣ)
    (h : HasParity (.untwisted Γ) ρ 1 ∧ GeneralLinearGroup.det.comp ρ = χ) (g : Γ) :
    Spectrum (ρ g) (χ g) := by
  refine ⟨congrArg Units.val (DFunLike.congr_fun h.2 g), ?_⟩
  obtain ⟨_, B, hB, _⟩ := (parityMatrix Γ _ _ ρ 1).mp h.1
  have he : (ρ g).val.transpose * B.val * (ρ g).val = B.val := hB g
  have ht : (ρ g).val.transpose = (B * (ρ g)⁻¹ * B⁻¹).val := by
    rw [Units.val_mul, Units.val_mul]
    conv_rhs => lhs; lhs; rw [← he]
    rw [mul_assoc _ (ρ g).val, Units.mul_inv, mul_one, mul_assoc, Units.mul_inv, mul_one]
  rw [← charpoly_transpose, ht, charpoly_conj]
  rfl

private lemma spectrum_of_residual {W : Type u} [Group W] [TopologicalSpace W]
    (η : Option (Quadratic W)) (π : (evenIndex m η).Param)
    (φ : LRep .nonarchimedean (evenIndex m η).Weil (evenIndex m η).degree)
    (hφ : RepresentsTemperedParameter (evenIndex m η) π φ) (g : W) :
    Spectrum (φ.val (g,1)) ((η.elim (1 : W →* ℂˣ) Subtype.val) g) := by
  obtain ⟨ρ,hρ,_ht⟩ := π.property
  obtain ⟨τ,hτ,_,he⟩ := hφ
  obtain ⟨S,hS⟩ := Quotient.exact (hρ.trans hτ.symm)
  let x : ASource .nonarchimedean (evenIndex m η).Weil := ((g,1),1)
  have hconj : S * ρ.val x * S⁻¹ = τ.val x := by rw [hS x, mul_inv_cancel_right]
  rw [← he]
  change Spectrum (τ.val x) _
  rw [← hconj]
  apply spectrum_conj
  have hd : (η.elim (1 : W →* ℂˣ) Subtype.val) g = discriminant η x := by cases η <;> rfl
  rw [hd]
  exact spectrum_of_parity ρ.val (discriminant η) _ht x

variable {L : Levi .even n} {a : Lattice n} {χ : Weight n}

open private mem_even from Langlands.Endoscopy.GenericIntertwining.EvenBlockGeometryProof

theorem mem_lines : a ∈ standardLines L χ ↔
    ((∃ j, axis j = a) ∨ (∃ j, -axis j = a)) ∧ restrict L a = χ := mem_even

theorem negate (ha : a ∈ standardLines L χ) : -a ∈ standardLines L (-χ) := by
  obtain ⟨h,he⟩ := mem_lines.mp ha
  refine mem_lines.mpr ⟨?_, by rw [map_neg, he]⟩
  rcases h with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact .inr ⟨j,rfl⟩
  · exact .inl ⟨j,(neg_neg _).symm⟩

theorem positive_iff (ha : a ∈ standardLines L χ) (l : Fin n) : 0 < a l ↔ a = axis l := by
  refine ⟨fun h => ?_, fun h => by simp [h,axis]⟩
  rcases (mem_lines.mp ha).1 with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · by_cases e : l = j
    · rw [e]
    · simp [axis,e] at h
  · by_cases e : l = j <;> simp [axis,e] at h

private lemma label {G : Type u} [Group G] [TopologicalSpace G] (ξ : G →ₜ* ℂˣ)
    (w : G) (hw : ξ w ^ 2 = 1) (L : Levi .even n) (l : Fin n)
    (hl : ξ w ≠ 1 → restrict L (axis l) = 0) (hc : (standardLines L 0).card = m)
    (A : ComplexGL m) (h : Spectrum A (ξ w)) :
    ∃ f : Lattice n → ℂˣ, (∀ a, f (-a) = (f a)⁻¹) ∧ IndexedDiagonal A
      (fun a : ↥(standardLines L 0) => (f a.val : ℂ) *
        (SignedOrbit.character ξ (decide (0 < a.val l)) w : ℂ)) := by
  have hn (a) (ha : a ∈ standardLines L 0) : -a ∈ standardLines L 0 := by
    simpa only [neg_zero] using negate ha
  by_cases e : ξ w = 1
  · obtain ⟨f,_,hf,hfA⟩ := classicalResidualDiagonal A (by rw [h.1,e]; rfl) h.2 _ hc hn
    refine ⟨f,hf,?_⟩
    have hξ (s : Bool) : (SignedOrbit.character ξ s w : ℂ) = 1 := by
      cases s <;> simp [SignedOrbit.character,e]
    simpa only [hξ,mul_one] using hfA
  have hξ : (ξ w : ℂ) = -1 := by
    have he : (ξ w : ℂ) ^ 2 = 1 := congrArg Units.val hw
    exact (sq_eq_one_iff.mp he).resolve_left fun h => e (Units.ext h)
  have hz : 0 ∉ standardLines L 0 := by
    intro h0
    rcases (mem_lines.mp h0).1 with ⟨j,hj⟩ | ⟨j,hj⟩ <;>
      have := congrFun hj j <;> simp [axis] at this
  obtain ⟨f,_,hf,hfA⟩ := evenResidualDiagonal A (h.1.trans hξ) h.2 _ hc hz hn (axis l)
    (mem_lines.mpr ⟨.inl ⟨_,rfl⟩,hl e⟩)
  refine ⟨f,hf,?_⟩
  have hc' (a : ↥(standardLines L 0)) :
      (SignedOrbit.character ξ (decide (0 < a.val l)) w : ℂ) =
      if a.val = axis l then -1 else 1 := by
    by_cases ha : a.val = axis l
    · rw [ite_eq_left ha, decide_eq_true ((positive_iff a.property l).mpr ha)]
      exact hξ
    · rw [ite_eq_right ha, decide_eq_false (mt (positive_iff a.property l).mp ha)]
      rfl
  simpa only [hc'] using hfA

end EvenBlocks

open EvenBlocks

theorem evenResidualTorus : EvenResidualTorusStatement.{u} := by
  intro p hp F d z hz ψ S hS η hη m n L l hl hc π φ₀ φ hφ he w
  have hsign := ((evenDiscriminant F d z hz ψ).2 η hη S hS).2 w
  have h : Spectrum (φ₀.val (w,1)) (S.sign w) := by
    rw [hsign]
    have hs := spectrum_of_residual η π φ hφ w.val
    have he' : φ.val (w.val,1) = φ₀.val (w,1) := he w.val 1
    rw [he'] at hs
    exact hs
  have hw : S.sign w ^ 2 = 1 := by
    rw [hsign]
    cases η with
    | none => exact one_pow _
    | some q => exact q.property.2.2 w.val
  obtain ⟨f,hneg,hdiag⟩ := label S.sign w hw L l
    (fun h => hl fun e => h (by rw [e]; rfl)) hc _ h
  refine ⟨fromAxes (fun j => Additive.ofMul (f (axis j))), ?_⟩
  intro t ht
  have he' (j : Fin n) (hj : restrict L (axis j) = 0) : (t (axis j)).toMul = f (axis j) := by
    rw [ht j hj, fromAxes_axis]
    rfl
  have hval (a : ↥(standardLines L 0)) : (t a.val).toMul = f a.val := by
    obtain ⟨a,ha⟩ := a
    change (t a).toMul = f a
    obtain ⟨ha,hr⟩ := mem_lines.mp ha
    rcases ha with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact he' j hr
    · rw [map_neg, neg_eq_zero] at hr
      rw [map_neg, hneg, toMul_neg, he' j hr]
  simpa only [hval] using hdiag

end Langlands.Endoscopy.GenericIntertwining
