import Langlands.BaseChange.Unitary.SimilitudeSplitSphericalExpansion

/-! # The regular split orbital identity from the product Satake evaluation -/

noncomputable section

set_option autoImplicit false

open Langlands.Unramified Langlands.CharZeroLocalField
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open scoped BigOperators

namespace Langlands.BaseChange.Unitary

section Separation

variable {p : ℕ} [Fact p.Prime] {K : PadicField p}

private def sphericalEvaluation {r : ℕ} (g : GeneralLinear (r + 1) K.Carrier) :
    SphericalHeckeAlgebra K r →ₗ[ℂ] ℂ where
  toFun f := sphericalValue r f g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem spherical_sum_eq {s m k : ℕ}
    (c : Fin m → ℂ) (d : Fin k → ℂ)
    (a : Fin m → SphericalHeckeAlgebra K s) (b : Fin k → SphericalHeckeAlgebra K s)
    (h : ∀ (z : Eigenvalues (s + 1)) (ω : SphericalHeckeAlgebra K s →ₐ[ℂ] ℂ),
      IsSatakeCharacter K s z ω → (∑ i, c i * ω (a i)) = ∑ j, d j * ω (b j)) :
    (∑ i, c i • a i) = ∑ j, d j • b j := by
  apply sub_eq_zero.mp
  apply (satakeCharacter p K s).2
  intro z ω hω
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, h z ω hω, sub_self]

private theorem product_sum_eq_of_satake {r m k : ℕ}
    (c : Fin m → ℂ) (d : Fin k → ℂ)
    (a₁ : Fin m → SphericalHeckeAlgebra K r) (a₂ : Fin m → SphericalHeckeAlgebra K 0)
    (b₁ : Fin k → SphericalHeckeAlgebra K r) (b₂ : Fin k → SphericalHeckeAlgebra K 0)
    (h : ∀ (z : Eigenvalues (r + 1)) (w : Eigenvalues 1)
      (ω : SphericalHeckeAlgebra K r →ₐ[ℂ] ℂ) (υ : SphericalHeckeAlgebra K 0 →ₐ[ℂ] ℂ),
      IsSatakeCharacter K r z ω → IsSatakeCharacter K 0 w υ →
      (∑ i, c i * (ω (a₁ i) * υ (a₂ i))) = ∑ j, d j * (ω (b₁ j) * υ (b₂ j)))
    (x : GeneralLinear (r + 1) K.Carrier) (y : GeneralLinear 1 K.Carrier) :
    (∑ i, c i * (sphericalValue r (a₁ i) x * sphericalValue 0 (a₂ i) y)) =
      ∑ j, d j * (sphericalValue r (b₁ j) x * sphericalValue 0 (b₂ j) y) := by
  have h_left (w : Eigenvalues 1) (υ : SphericalHeckeAlgebra K 0 →ₐ[ℂ] ℂ)
      (hw : IsSatakeCharacter K 0 w υ) :
      (∑ i, (c i * υ (a₂ i)) • a₁ i) = ∑ j, (d j * υ (b₂ j)) • b₁ j := by
    apply spherical_sum_eq
    intro z ω hz
    calc
      _ = ∑ i, c i * (ω (a₁ i) * υ (a₂ i)) :=
        Finset.sum_congr rfl fun i _ =>
          (mul_right_comm (c i) (υ (a₂ i)) (ω (a₁ i))).trans (mul_assoc _ _ _)
      _ = ∑ j, d j * (ω (b₁ j) * υ (b₂ j)) := h z w ω υ hz hw
      _ = _ := Finset.sum_congr rfl fun j _ =>
        ((mul_right_comm (d j) (υ (b₂ j)) (ω (b₁ j))).trans (mul_assoc _ _ _)).symm
  have h_right :
      (∑ i, (c i * sphericalValue r (a₁ i) x) • a₂ i) =
        ∑ j, (d j * sphericalValue r (b₁ j) x) • b₂ j := by
    apply spherical_sum_eq
    intro w υ hw
    have he := congrArg (sphericalEvaluation x) (h_left w υ hw)
    simp only [map_sum, map_smul, smul_eq_mul] at he
    change (∑ i, (c i * υ (a₂ i)) * sphericalValue r (a₁ i) x) =
      ∑ j, (d j * υ (b₂ j)) * sphericalValue r (b₁ j) x at he
    exact (Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _).trans
      (he.trans (Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _))
  have he := congrArg (sphericalEvaluation y) h_right
  simp only [map_sum, map_smul, smul_eq_mul] at he
  change (∑ i, (c i * sphericalValue r (a₁ i) x) * sphericalValue 0 (a₂ i) y) =
    ∑ j, (d j * sphericalValue r (b₁ j) x) * sphericalValue 0 (b₂ j) y at he
  exact (Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm).trans
    (he.trans (Finset.sum_congr rfl fun j _ => mul_assoc _ _ _))

end Separation

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {r : ℕ} (D : UnramifiedSimilitudeDatum F (r + 1))
  (P : D.base.SplitCoefficients) (A : D.extension.Cycle D.generator D.degree)

local notation "K" => CharZeroLocalField.padicField F
local notation "L" => A.fieldPadic

/-- Product evaluation of the normalized split Borel integrals on finite spherical sums.
The upper character is pulled back by the torus norm, and each cycle component is evaluated
at the field-degree powers of the base Satake parameters. -/
def SplitSatakeComparison : Prop :=
  ∀ (z : Eigenvalues (r + 1)) (w : Eigenvalues 1)
    (ω : SphericalHeckeAlgebra K r →ₐ[ℂ] ℂ) (υ : SphericalHeckeAlgebra K 0 →ₐ[ℂ] ℂ)
    (ωL : SphericalHeckeAlgebra L r →ₐ[ℂ] ℂ) (υL : SphericalHeckeAlgebra L 0 →ₐ[ℂ] ℂ),
    IsSatakeCharacter K r z ω → IsSatakeCharacter K 0 w υ →
    IsSatakeCharacter L r (z.power A.fieldDegree) ωL →
    IsSatakeCharacter L 0 (w.power A.fieldDegree) υL →
    ∃ χ : D.base.UnramifiedCharacter,
      (∀ (f : SchwartzBruhat D.base.G) (m : ℕ) (c : Fin m → ℂ)
          (a : Fin m → SphericalHeckeAlgebra K r) (b : Fin m → SphericalHeckeAlgebra K 0),
        (∀ x, f x = ∑ i, c i * (sphericalValue r (a i) (P.groupLinearEquiv x).1 *
          sphericalValue 0 (b i) (P.groupLinearEquiv x).2)) →
        D.base.satakeTransform f χ.val = ∑ i, c i * (ω (a i) * υ (b i))) ∧
      (∀ (φ : SchwartzBruhat D.upper.G) (m : ℕ) (c : Fin m → ℂ)
          (t : Fin m → SplitSphericalTensor D A),
        (∀ x, φ x = ∑ i, c i * (t i).toConcordant.upperFunction P x) →
        D.upper.satakeTransform φ (χ.val.comp D.torusNorm) =
          ∑ i, c i * ((∏ j, ωL ((t i).linear j)) * ∏ j, υL ((t i).multiplier j)))

namespace SplitSphericalTensor

variable {D A}

/-- A coefficient can be absorbed in the first component of the general linear tuple. -/
def scale (c : ℂ) (t : SplitSphericalTensor D A) : SplitSphericalTensor D A :=
  ⟨Fin.cons (c • t.linear 0) (fun i => t.linear i.succ), t.multiplier⟩

private theorem sphericalValue_smul {p : ℕ} [Fact p.Prime] {T : PadicField p} {s : ℕ}
    (c : ℂ) (a : SphericalHeckeAlgebra T s) (x : GeneralLinear (s + 1) T.Carrier) :
    sphericalValue s (c • a) x = c * sphericalValue s a x := rfl

theorem scale_upperFunction (c : ℂ) (t : SplitSphericalTensor D A)
    (P : D.base.SplitCoefficients) (x : D.upper.G) :
    (t.scale c).toConcordant.upperFunction P x = c * t.toConcordant.upperFunction P x := by
  rw [toConcordant_upperFunction, toConcordant_upperFunction]
  let a := (D.upperSplitCoefficients P).groupLinearEquiv x
  let v (i : Fin (A.lengthPred + 1)) := sphericalValue r (t.linear i)
    (A.linearCoordinates (r + 1) a.1 i)
  let v' (i : Fin (A.lengthPred + 1)) := sphericalValue r ((t.scale c).linear i)
    (A.linearCoordinates (r + 1) a.1 i)
  let w := ∏ i, sphericalValue 0 (t.multiplier i) (A.linearCoordinates 1 a.2 i)
  have h₀ : v' 0 = c * v 0 := sphericalValue_smul c (t.linear 0) _
  have hsucc (i : Fin A.lengthPred) : v' i.succ = v i.succ := rfl
  change (∏ i, v' i) * w = c * ((∏ i, v i) * w)
  rw [Fin.prod_univ_succ v', Fin.prod_univ_succ v, h₀]
  simp only [hsucc, mul_assoc]

theorem scale_baseFunction (c : ℂ) (t : SplitSphericalTensor D A)
    (P : D.base.SplitCoefficients) (x : D.base.G) :
    (t.scale c).toConcordant.baseFunction P x = c * t.toConcordant.baseFunction P x := by
  rw [toConcordant_baseFunction, toConcordant_baseFunction]
  have he : (List.ofFn (t.scale c).linear).prod = c • (List.ofFn t.linear).prod := by
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [scale, List.prod_cons, Fin.cons_zero, Fin.cons_succ, smul_mul_assoc]
  rw [he, map_smul]
  exact (congrArg (· * _) (sphericalValue_smul c (A.fieldBaseChange r (List.ofFn t.linear).prod)
    (P.groupLinearEquiv x).1)).trans (mul_assoc _ _ _)

end SplitSphericalTensor

set_option maxHeartbeats 600000 in
/-- The product Satake evaluation identifies a spherical norm pair with its expansion
in transferred cyclic tensors. -/
theorem splitTensorExpansion_of_isNormPair (hS : D.SplitSatakeComparison P A)
    {f : SchwartzBruhat D.base.G} {φ : SchwartzBruhat D.upper.G} (h : IsNormPair D f φ) :
    IsSplitTensorExpansion D P f φ := by
  obtain ⟨m, c, a₁, a₂, hF⟩ := D.baseSpherical_expansion P f h.1
  obtain ⟨k, d, t, hL⟩ := D.upperSpherical_expansion P A φ h.2.1
  let b₁ (i : Fin k) := A.fieldBaseChange r (List.ofFn (t i).linear).prod
  let b₂ (i : Fin k) := A.fieldBaseChange 0 (List.ofFn (t i).multiplier).prod
  have hchar (z : Eigenvalues (r + 1)) (w : Eigenvalues 1)
      (ω : SphericalHeckeAlgebra K r →ₐ[ℂ] ℂ) (υ : SphericalHeckeAlgebra K 0 →ₐ[ℂ] ℂ)
      (hz : IsSatakeCharacter K r z ω) (hw : IsSatakeCharacter K 0 w υ) :
      (∑ i, c i * (ω (a₁ i) * υ (a₂ i))) = ∑ j, d j * (ω (b₁ j) * υ (b₂ j)) := by
    obtain ⟨ωL, hωL⟩ := (satakeCharacter _ L r).1 (z.power A.fieldDegree)
    obtain ⟨υL, hυL⟩ := (satakeCharacter _ L 0).1 (w.power A.fieldDegree)
    obtain ⟨χ, heF, heL⟩ := hS z w ω υ ωL υL hz hw hωL hυL
    have hω := A.fieldBaseChange_spec r z ω ωL hz hωL
    have hυ := A.fieldBaseChange_spec 0 w υ υL hw hυL
    have htransfer₁ (i : Fin k) : ω (b₁ i) = ∏ j, ωL ((t i).linear j) := by
      change (ω.comp (A.fieldBaseChange r)) _ = _
      rw [hω, map_list_prod, List.map_ofFn, List.prod_ofFn]
      rfl
    have htransfer₂ (i : Fin k) : υ (b₂ i) = ∏ j, υL ((t i).multiplier j) := by
      change (υ.comp (A.fieldBaseChange 0)) _ = _
      rw [hυ, map_list_prod, List.map_ofFn, List.prod_ofFn]
      rfl
    rw [← heF f m c a₁ a₂ hF, h.2.2 χ, heL φ k d t hL]
    exact Finset.sum_congr rfl fun i _ => by rw [htransfer₁, htransfer₂]
  refine ⟨k, fun i => ((t i).scale (d i)).toConcordant, fun x => ?_, fun x => ?_⟩
  · rw [hF]
    refine (product_sum_eq_of_satake c d a₁ a₂ b₁ b₂ hchar
      (P.groupLinearEquiv x).1 (P.groupLinearEquiv x).2).trans ?_
    exact Finset.sum_congr rfl fun i _ => by
      rw [SplitSphericalTensor.scale_baseFunction, SplitSphericalTensor.toConcordant_baseFunction]
  · rw [hL]
    exact Finset.sum_congr rfl fun i _ => ((t i).scale_upperFunction (d i) P x).symm

/-- The regular split fundamental lemma follows from the normalized product Satake evaluation
in the chosen coefficient cycle. -/
theorem regularFundamentalLemma_of_splitSatakeComparison (hS : D.SplitSatakeComparison P A)
    {f : SchwartzBruhat D.base.G} {φ : SchwartzBruhat D.upper.G} (h : IsNormPair D f φ) :
    RegularStableMatching D f φ :=
  D.regularStableMatching_of_splitTensorExpansion P (D.splitTensorExpansion_of_isNormPair P A hS h)

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
