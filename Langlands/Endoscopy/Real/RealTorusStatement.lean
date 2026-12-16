import Langlands.Endoscopy.Real.RealPlaneStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalGeometry

/-! # Special orthogonal torus coordinates for stable discrete real parameters -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Parameter Weil.Archimedean RealWeil

/-- Hyperbolic coordinates, including the two isotropic directions of the last plane. -/
def torusPairs (m : ℕ) : Space m ℂ ≃ₗ[ℂ] (Half m → ℂ × ℂ) where
  toFun x i := match i with
    | some l => (x (.inl (some l)), x (.inr (some l)))
    | none => (x (.inl none) + x (.inr none), x (.inl none) - x (.inr none))
  invFun y i := match i with
    | .inl (some l) => (y (some l)).1
    | .inr (some l) => (y (some l)).2
    | .inl none => ((y none).1 + (y none).2) / 2
    | .inr none => ((y none).1 - (y none).2) / 2
  left_inv x := by funext i; rcases i with (_ | _) | (_ | _) <;> dsimp <;> ring
  right_inv y := by funext i; cases i <;> apply Prod.ext <;> dsimp <;> ring
  map_add' x y := by funext i; cases i <;> apply Prod.ext <;> simp <;> ring
  map_smul' a x := by funext i; cases i <;> apply Prod.ext <;> simp <;> ring

variable {m : ℕ} {ρ : RealWeil →* full m (1 : ℂˣ)} {k : Fin m → ℕ}

/-- The stable torus weight has zero as its final coordinate. -/
def stableWeight (k : Fin m → ℕ) : Half m → ℕ
  | some i => k i
  | none => 0

/-- Linear coordinates for the complex characters and the lift of conjugation. -/
def IsWeightBasis (ρ : RealWeil →* full m (1 : ℂˣ)) (k : Fin m → ℕ)
    (e : Space m ℂ ≃ₗ[ℂ] (Half m → ℂ × ℂ)) : Prop :=
  ∀ w x i, e ((ρ w).val x) i = twoDimensionalAction (planeCharacter (stableWeight k i)) w (e x i)

/-- The same normal form reached by conjugation in the connected dual group. -/
def HasRealTorus (ρ : RealWeil →* full m (1 : ℂˣ)) (k : Fin m → ℕ) : Prop :=
  ∃ g : dual m, IsWeightBasis ρ k (g.val.val.trans (torusPairs m))

private def cross (x y : ℂ × ℂ) := x.1 * y.2 + x.2 * y.1

private theorem pairing_torusPairs (x y : Space m ℂ) :
    pairing m (1 : ℂˣ) x y = ∑ i, cross (torusPairs m x i) (torusPairs m y i) := by
  rw [Fintype.sum_option]
  simp only [pairing, cross, torusPairs, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Units.val_one]
  ring

private theorem cross_invariant (b : ℕ) (w : RealWeil) (x y : ℂ × ℂ) :
    cross (twoDimensionalAction (planeCharacter b) w x)
      (twoDimensionalAction (planeCharacter b) w y) = cross x y := by
  have hc (z : ComplexWeil) (x y : ℂ × ℂ) :
      cross (twoDimensionalAction (planeCharacter b) (ofComplex z) x)
        (twoDimensionalAction (planeCharacter b) (ofComplex z) y) = cross x y := by
    simp only [twoDimensionalAction_ofComplex, planeCharacter_star, cross]
    have h := Units.mul_inv (planeCharacter b z)
    calc
      _ = (planeCharacter b z).val * ((planeCharacter b z)⁻¹).val * cross x y := by
        unfold cross
        ring
      _ = _ := by rw [h, one_mul]; rfl
  rcases cases_complex_j w with he | he
  · rw [he, hc]
  · rw [he, map_mul, Module.End.mul_apply, Module.End.mul_apply, hc]
    simp [cross, add_comm]

private theorem zero_swap (w : RealWeil) (x : ℂ × ℂ) :
    (twoDimensionalAction (planeCharacter 0) w x).swap =
      twoDimensionalAction (planeCharacter 0) w x.swap := by
  have hc (z : ComplexWeil) (x : ℂ × ℂ) :
      twoDimensionalAction (planeCharacter 0) (ofComplex z) x = x := by
    have h (t : ComplexWeil) : planeCharacter 0 t = 1 := pow_zero (t / star t)
    simp [twoDimensionalAction_ofComplex, h]
  rcases cases_complex_j w with he | he
  · rw [he, hc, hc]
  · rw [he, map_mul, Module.End.mul_apply, Module.End.mul_apply, hc, hc]
    simp

/-- The pinned reflection switches the zero-weight pair, so preserves the normal form. -/
theorem IsWeightBasis.reflect {g : Space m ℂ ≃ₗ[ℂ] Space m ℂ}
    (h : IsWeightBasis ρ k (g.trans (torusPairs m))) :
    IsWeightBasis ρ k ((g.trans (epsilon m (1 : ℂˣ)).val).trans (torusPairs m)) := by
  intro w x i
  have he := h w x i
  simp only [LinearEquiv.trans_apply] at he ⊢
  cases i with
  | some i => simpa [torusPairs, epsilon, EvenOrthogonal.reflect] using he
  | none =>
    have hs (y : Space m ℂ) : torusPairs m ((epsilon m (1 : ℂˣ)).val y) none =
        (torusPairs m y none).swap := by
      simp [torusPairs, epsilon, EvenOrthogonal.reflect, sub_eq_add_neg]
    rw [hs, he, hs, stableWeight, zero_swap]

/-- Via the invariant square root, an arbitrary weight basis can be replaced by
one preserving the orthogonal form and the orientation. -/
theorem IsWeightBasis.specialize {e : Space m ℂ ≃ₗ[ℂ] (Half m → ℂ × ℂ)}
    (h : IsWeightBasis ρ k e) : HasRealTorus ρ k := by
  let F := form m (1 : ℂˣ)
  let B : LinearMap.BilinForm ℂ (Space m ℂ) :=
    LinearMap.mk₂ ℂ F F.map_add_left F.map_smul_left F.map_add_right (fun a x y => by
      change F x (a • y) = a * F x y
      rw [F.map_smul_right, mul_comm]
      rfl)
  have hn := form_nondegenerate m (1 : ℂˣ)
  have hB : B.Nondegenerate := ⟨hn, fun _ hy => hn.eq_zero_of_right hy⟩
  have hs (x y) : B x y = B y x := by
    simpa only [Units.val_one, Int.cast_one, one_mul] using! F.conj_swap y x
  let g := e.trans (torusPairs m).symm
  let D := LinearMap.BilinForm.congr g.symm B
  have hd (x y) : D x y = ∑ i, cross (e x i) (e y i) := by
    change pairing m (1 : ℂˣ) (g x) (g y) = _
    simp only [pairing_torusPairs, g, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have hi (w : RealWeil) (x y) : D ((ρ w).val x) ((ρ w).val y) = D x y := by
    rw [hd, hd]
    apply Finset.sum_congr rfl
    intro i _
    rw [h, h, cross_invariant]
  obtain ⟨T, hT, ht⟩ := invariant_symmetric_congruence (fun w => (ρ w).val) D B
    (hB.congr g.symm) hB (fun x y => hs (g x) (g y)) hs hi (fun w => (ρ w).property)
  let u : full m (1 : ℂˣ) := ⟨T.trans g, ht⟩
  have hu : IsWeightBasis ρ k (u.val.trans (torusPairs m)) := by
    intro w x i
    simp only [u, g, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hT, h w]
  rcases det_eq_one_or_neg_one u with ho | ho
  · exact ⟨⟨u, Units.ext ho⟩, hu⟩
  · refine ⟨⟨epsilon m (1 : ℂˣ) * u, ?_⟩, hu.reflect⟩
    change det m (1 : ℂˣ) (epsilon m (1 : ℂˣ) * u) = 1
    rw [map_mul, det_epsilon, show det m (1 : ℂˣ) u = -1 from
      Units.ext ho, neg_mul_neg, one_mul]

/-- Two parameters with the same coordinates are conjugate in the special group. -/
theorem HasRealTorus.conjugate {τ : RealWeil →* full m (1 : ℂˣ)}
    (h : HasRealTorus ρ k) (h' : HasRealTorus τ k) :
    ∃ g : dual m, ∀ w, g.val * ρ w = τ w * g.val := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨b⁻¹ * a, fun w => ?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply (b.val.val.trans (torusPairs m)).injective
  funext i
  change torusPairs m (b.val.val (b.val.val.symm (a.val.val ((ρ w).val x)))) i =
    (b.val.val.trans (torusPairs m)) ((τ w).val (b.val.val.symm (a.val.val x))) i
  rw [hb, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact ha w x i

/-- The positive, strictly decreasing coordinates, followed by the final zero,
are uniquely determined by a multiplicity-free real parameter with both lines. -/
def RealTorusStatement : Prop :=
  ∀ {m t : ℕ} {χ : RealWeil →* ℤˣ} (φ : OrthogonalSection m χ)
    (D : OrthogonalBlocks φ.toFull (Fin t)),
    IsL (k := .archimedean) (W := RealWeil) φ.toGL → D.HasRealLines →
    ∃! k : Fin m → ℕ, StrictAnti k ∧ (∀ i, 0 < k i) ∧ HasRealTorus φ.toFull k

/-- In particular these coordinates exist and are unique under the intrinsic
hypotheses on a stable parameter with finite dual centralizer. -/
theorem RealTorusStatement.of_stable (h : RealTorusStatement)
    (hb : OrthogonalBlockExistenceStatement.{0}) (hc : CommutingSemisimplicityStatement.{0,0,0})
    (ho : RealOddBlocksStatement.{0}) (hd : OrthogonalBlockCentralizerStatement.{0,0})
    {χ : RealWeil →* ℤˣ} (φ : OrthogonalSection m χ)
    (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL)
    (hf : Finite φ.dualCentralizer) (hs : φ.Stable) :
    ∃! k : Fin m → ℕ, StrictAnti k ∧ (∀ i, 0 < k i) ∧ HasRealTorus φ.toFull k := by
  obtain ⟨_, ⟨D⟩⟩ := (hb.realWeil orthogonalSection hc φ hφ).mp hf
  exact h φ D hφ ((ho.stable hd D).mp (((orthogonalSection m χ).2 φ).2.2.2.mpr hs))

end Langlands.Endoscopy.Real
