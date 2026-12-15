import Langlands.Endoscopy.Parameter.DeligneMonodromy
import Langlands.WeilDeligne.Basic
import Langlands.Weil.Representation.Predicates

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind

universe u v
variable {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] {N : ℕ}
    (ν : WeilNorm W) (φ : LRep nonarchimedean W N)

/-- Restrict to the graph of the norm diagonal in the Deligne factor. -/
def wdWeil : W →* ComplexGL N :=
  φ.val.comp ((MonoidHom.id W).prod ν.diagonal)

theorem wdWeil_continuous : Continuous (fun w => (wdWeil ν φ w).val) := by
  have he (w : W) : (wdWeil ν φ w).val = (lWeil φ.val w).val *
      (φ.val (deligneIn nonarchimedean W (ν.diagonal w))).val := by
    rw [← Units.val_mul, lWeil, ← map_mul]
    change (φ.val (w, ν.diagonal w)).val = (φ.val (w * 1, 1 * ν.diagonal w)).val
    rw [mul_one, one_mul]
  simp only [he]
  apply (Units.continuous_val.comp φ.property.2.1).mul
  apply continuous_matrix
  intro i j
  obtain ⟨p, hp⟩ := φ.property.2.2 i j
  simp only [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p q h k => simp only [map_add]; exact h.add k
  | mul_X p x h =>
    simp only [map_mul, MvPolynomial.eval_X]
    apply h.mul
    have hh := Complex.continuous_ofReal.comp ν.half.continuous
    have hi := hh.inv₀ (fun w => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ν.positive w)).ne')
    obtain ⟨r,s⟩ := x
    fin_cases r <;> fin_cases s <;>
      simp [entries] <;>
      first | exact hh | exact hi | exact continuous_const

theorem wdWeil_scale (w : W) :
    (wdWeil ν φ w).val * deligneMonodromy φ * (wdWeil ν φ w⁻¹).val =
      (ν.norm w : ℂ) • deligneMonodromy φ := by
  have e : (ν.half w : ℂ)^2 = (ν.norm w : ℂ) := by
    rw [← Complex.ofReal_pow, show ν.half w = Real.sqrt (ν.norm w) from rfl,
      Real.sq_sqrt (ν.positive w).le]
  have h := deligneMonodromy_scale φ w (ν.half w : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ν.positive w)).ne')
  rw [e] at h
  change (wdWeil ν φ w).val * _ = _ * (wdWeil ν φ w).val at h
  rw [h, mul_assoc, map_inv, Units.mul_inv, mul_one]

variable {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (e : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] Module.End ℂ V)
    (χ : W →* ℂˣ) (hχ : ∀ w, (χ w : ℂ) = (ν.norm w : ℂ))

/-- The Weil–Deligne pair on a coordinate realization, with matching covariance character. -/
def wdPair (h : ∀ w, (χ w : ℂ) = (ν.norm w : ℂ)) :
    WeilDeligneRepresentation.{0,u,v} ℂ W χ where
  toFiniteRepresentation := FiniteRepresentation.of
    (e.toMonoidHom.comp ((Units.coeHom _).comp (wdWeil ν φ)))
  monodromy := e (deligneMonodromy φ)
  nilpotent := (deligneMonodromy_nilpotent φ).map e
  covariance w := by
    change e (wdWeil ν φ w).val * e _ * e (wdWeil ν φ w⁻¹).val = _
    rw [← map_mul, ← map_mul, wdWeil_scale, map_smul, h]

theorem wdPair_continuous : (wdPair ν φ e χ hχ).toFiniteRepresentation.IsContinuous := by
  let := moduleTopology ℂ (Module.End ℂ V)
  let := IsModuleTopology.toContinuousAdd ℂ (Module.End ℂ V)
  let : IsModuleTopology ℂ (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (IsModuleTopology ℂ (Fin N → Fin N → ℂ))
  exact (IsModuleTopology.continuous_of_linearMap e.toLinearMap).comp (wdWeil_continuous ν φ)

/-- Simultaneous conjugacy induces an isomorphism of pairs in any fixed coordinates. -/
def wdPairEquiv (ψ : LRep nonarchimedean W N) (g : ComplexGL N)
    (hg : ∀ t, g * φ.val t = ψ.val t * g) :
    WeilDeligneRepresentation.Equiv (wdPair ν φ e χ hχ) (wdPair ν ψ e χ hχ) where
  representationEquiv := Representation.Equiv.mk
    (LinearMap.GeneralLinearGroup.toLinearEquiv (Units.map e.toMonoidHom g)) (by
      intro w
      change e g.val * e (wdWeil ν φ w).val = e (wdWeil ν ψ w).val * e g.val
      rw [← map_mul, ← map_mul]
      exact congrArg e (congrArg Units.val (hg (w, ν.diagonal w))))
  comm_monodromy := by
    change e g.val * e (deligneMonodromy φ) = e (deligneMonodromy ψ) * e g.val
    rw [← map_mul, ← map_mul]
    have h := deligneMonodromy_intertwine φ ψ g.val 1 (by
      intro z
      rw [one_mul]
      exact congrArg Units.val (hg (deligneIn nonarchimedean W (deligneRoot z))))
    rw [one_smul] at h
    exact congrArg e h

/-- Send L-parameter classes to isomorphism classes of Weil–Deligne pairs. -/
def wdClass (e : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] Module.End ℂ V) (h : ∀ w, (χ w : ℂ) = (ν.norm w : ℂ)) : LClass nonarchimedean W N →
    WeilDeligneRepresentation.IsomorphismClasses.{0,u,v} ℂ W χ :=
  Quotient.lift (fun ψ => WeilDeligneRepresentation.classOf (wdPair ν ψ e χ h)) (by
    rintro φ ψ ⟨g,hg⟩
    exact (WeilDeligneRepresentation.classOf_eq_iff _ _).mpr ⟨wdPairEquiv ν φ e χ h ψ g hg⟩)

/-- Coordinate realization in a chosen universe for common-closure factors. -/
def wdCoordinates (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (ULift.{v} (Fin n → ℂ)) :=
  Matrix.toLinAlgEquiv'.trans (LinearEquiv.conjAlgEquiv ℂ ULift.moduleEquiv.symm)

end Langlands.Endoscopy.Parameter
