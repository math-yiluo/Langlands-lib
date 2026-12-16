import Langlands.Endoscopy.Real.CompactBinaryCentralizerStatement
import Langlands.Endoscopy.Real.RealOuterPacketStatement
import Langlands.Endoscopy.Real.RealEllipticCharacterStatement

/-! # The circle chart and norm character on a real anisotropic plane -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil

namespace CompactBinary

variable {d : ℝˣ} {r : ℝ}

/-- Complex coordinate in which the norm form is half the given form. -/
def coordinate (r : ℝ) (v : Space 0 ℝ) : ℂ :=
  (v (.inl none) : ℂ) + Complex.I * (r * v (.inr none) : ℝ)

theorem coordinate_norm (hr : r ^ 2 = -d.val) (v : Space 0 ℝ) :
    pairing 0 d v v = 2 * Complex.normSq (coordinate r v) := by
  simp [pairing, Complex.normSq_apply, coordinate]
  ring_nf
  rw [hr]
  ring

theorem coordinate_injective (hr : r ^ 2 = -d.val) : Function.Injective (coordinate r) := by
  have h : r ≠ 0 := fun h => d.ne_zero (neg_eq_zero.mp (hr.symm.trans (by simp [h])))
  intro v w he
  have h₁ := congrArg Complex.re he
  have h₂ := congrArg Complex.im he
  simp [coordinate] at h₁ h₂
  funext i
  rcases i with (_ | j) | (_ | j)
  · exact h₁
  · exact Fin.elim0 j
  · exact h₂.resolve_right h
  · exact Fin.elim0 j

theorem coordinate_reflect (r : ℝ) (v : Space 0 ℝ) :
    coordinate r (reflect 0 ℝ v) = starRingEnd ℂ (coordinate r v) := by
  simp [coordinate, reflect]

theorem coordinate_neg (r : ℝ) (v : Space 0 ℝ) :
    coordinate (-r) v = starRingEnd ℂ (coordinate r v) := by
  simp [coordinate]

/-- A topological group chart in which the action is multiplication. -/
def IsRotation (r : ℝ) (e : Circle ≃ₜ* special 0 d) : Prop :=
  ∀ t v, coordinate r ((e t).val.val v) = (t : ℂ) * coordinate r v

variable {e : Circle ≃ₜ* special 0 d}

theorem IsRotation.unique (h : IsRotation r e) (hr : r ^ 2 = -d.val)
    {f : Circle ≃ₜ* special 0 d} (hf : IsRotation r f) : e = f := by
  apply ContinuousMulEquiv.ext
  intro t
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.ext
  exact fun v => coordinate_injective hr ((h t v).trans (hf t v).symm)

theorem IsRotation.orientation (h : IsRotation r e) (hr : r ^ 2 = -d.val)
    {f : Circle ≃ₜ* special 0 d} (hf : IsRotation (-r) f) (t : Circle) : f t = e t⁻¹ := by
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  apply coordinate_injective hr
  have h' := congrArg (starRingEnd ℂ) (hf t v)
  rw [coordinate_neg, coordinate_neg, starRingEnd_self_apply, map_mul,
    starRingEnd_self_apply] at h'
  rw [h', h, Circle.coe_inv_eq_conj]

theorem IsRotation.inversion (h : IsRotation r e) (hr : r ^ 2 = -d.val) (t : Circle) :
    action 0 d (-1) (e t) = e t⁻¹ := by
  apply Subtype.ext
  rw [action_neg_one]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  apply coordinate_injective hr
  change coordinate r (reflect 0 ℝ ((e t).val.val (reflect 0 ℝ v))) = _
  rw [coordinate_reflect, h, map_mul, coordinate_reflect, starRingEnd_self_apply, h,
    Circle.coe_inv_eq_conj]

theorem IsRotation.compact (_h : IsRotation r e) : CompactSpace (special 0 d) :=
  e.toHomeomorph.compactSpace

/-- The real norm of a complex point of the anisotropic torus. -/
def normPoint (z : ComplexWeil) : Circle := ellipticNorm (m := 0) (fun _ => z) none

theorem normPoint_surjective : Function.Surjective normPoint := by
  intro t
  obtain ⟨z, hz⟩ := ellipticNorm_surjective 0 (fun _ => t)
  exact ⟨z none, congrFun hz none⟩

theorem normPoint_eq (z : ComplexWeil) : Circle.toUnits (normPoint z) = z / star z :=
  Units.ext rfl

theorem IsRotation.invariant_iff (h : IsRotation r e) (hr : r ^ 2 = -d.val)
    (ξ : special 0 d →ₜ* ℂˣ) : (∀ g, ξ (action 0 d (-1) g) = ξ g) ↔ ξ = 1 := by
  constructor
  · intro hi
    ext g : 1
    obtain ⟨t, rfl⟩ := e.surjective g
    have hs : ∃ u : Circle, u * u = t := by
      let u := Circle.exp (Complex.arg t / 2)
      refine ⟨u, ?_⟩
      unfold u
      rw [← sq, ← Circle.exp_natCast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      apply Circle.ext
      simpa only [Circle.coe_exp, Circle.norm_coe, Complex.ofReal_one, one_mul] using
        Complex.norm_mul_exp_arg_mul_I (t : ℂ)
    obtain ⟨u, hu⟩ := hs
    have hx := hi (e u)
    rw [h.inversion hr, map_inv, map_inv] at hx
    rw [← hu, map_mul, map_mul]
    exact (congrArg (· * ξ (e u)) hx.symm).trans (inv_mul_cancel _)
  · rintro rfl g
    rfl

variable {χ : RealWeil →* ℤˣ}

/-- Pull the real character back by the norm and write the resulting values
in the chosen split coordinate on the dual group. -/
def Matches (e : Circle ≃ₜ* special 0 d) (u : ℂˣ ≃* dual 0)
    (φ : OrthogonalSection 0 χ) (ξ : special 0 d →ₜ* ℂˣ) : Prop :=
  ∀ z, (φ.val (ofComplex z)).left = u (ξ (e (normPoint z)))

theorem Matches.unique {u : ℂˣ ≃* dual 0} {φ : OrthogonalSection 0 χ}
    {ξ η : special 0 d →ₜ* ℂˣ} (h : Matches e u φ ξ) (h' : Matches e u φ η) : ξ = η := by
  ext g : 1
  obtain ⟨t, rfl⟩ := e.surjective g
  obtain ⟨z, rfl⟩ := normPoint_surjective t
  exact u.injective ((h z).symm.trans (h' z))

theorem stable_iff_matches_one (hj : χ j = -1) (φ : OrthogonalSection 0 χ)
    (e : Circle ≃ₜ* special 0 d) (u : ℂˣ ≃* dual 0) :
    φ.Stable ↔ Matches e u φ 1 := by
  rw [stable_iff φ hj]
  simp [Matches]

theorem IsRotation.stable_iff_invariant (h : IsRotation r e) (hr : r ^ 2 = -d.val)
    (hj : χ j = -1) (φ : OrthogonalSection 0 χ) (u : ℂˣ ≃* dual 0) :
    φ.Stable ↔ ∃! ξ : special 0 d →ₜ* ℂˣ, Matches e u φ ξ ∧
      ∀ g, ξ (action 0 d (-1) g) = ξ g := by
  rw [stable_iff_matches_one hj φ e u]
  constructor
  · intro hm
    exact ⟨1, ⟨hm, fun _ => rfl⟩, fun _ hξ => hξ.1.unique hm⟩
  · rintro ⟨ξ, ⟨hm, hi⟩, _⟩
    rw [(h.invariant_iff hr ξ).mp hi] at hm
    exact hm

end CompactBinary

/-- The compact form of the binary torus chart. -/
def CompactBinaryChartStatement : Prop :=
  ∀ (d : ℝˣ) (r : ℝ), r ^ 2 = -d.val →
    ∃! e : Circle ≃ₜ* special 0 d, CompactBinary.IsRotation r e

end Langlands.Endoscopy.Real
