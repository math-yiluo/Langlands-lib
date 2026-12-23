import Langlands.Endoscopy.Weighted.ParameterSequences

/-! # Quotient defect and unordered coordinates on a symmetric orbit -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted

variable {F L Ω : Type} [Field F] [NormedField L] [Field Ω] [Algebra F L] [Algebra F Ω]
  (τ : Gal(L/F)) (hτ : Function.Involutive τ) (g : RootOrbitUnits.Gauge τ Ω)

namespace RootOrbitUnits

theorem quotient_defect (σ : Gal(Ω/F)) (t : normOne τ Ω) (i : L →ₐ[F] Ω) (hi : i ∈ g.pos) :
    coord ((quotientSequence τ hτ g).defect σ t).val i =
      if σ.symm.toAlgHom.comp i ∈ g.pos then 1 else (coord (σ • t.val) i)⁻¹ := by
  have he : ((quotientSequence τ hτ g).defect σ t).val =
      σ • positivePart τ g t.val / positivePart τ g (σ • t.val) :=
    (quotientSequence τ hτ g).inc_defect σ t
  rw [he, map_div, Pi.div_apply, coord_positivePart, ite_eq_left hi]
  change Units.map σ.toMonoidHom (coord (positivePart τ g t.val) (σ.symm.toAlgHom.comp i)) /
    Units.map σ.toMonoidHom (coord t.val (σ.symm.toAlgHom.comp i)) = _
  rw [coord_positivePart]
  split
  · exact div_self' _
  · rw [map_one, one_div]
    rfl

namespace Gauge
variable {τ}

def representative (i : L →ₐ[F] Ω) : g.pos :=
  if h : i ∈ g.pos then ⟨i, h⟩ else ⟨i.comp τ.toAlgHom, (g.flip _).mpr h⟩

@[simp] theorem representative_val (i : g.pos) : g.representative i.val = i := by
  simp [representative, i.property]

include hτ in
theorem representative_opp (i : L →ₐ[F] Ω) :
    g.representative (i.comp τ.toAlgHom) = g.representative i := by
  have he : (i.comp τ.toAlgHom).comp τ.toAlgHom = i := AlgHom.ext fun x => congrArg i (hτ x)
  apply Subtype.ext
  by_cases h : i ∈ g.pos <;> simp [representative, g.flip, h, he]

end Gauge

theorem coord_representative (x : pairs τ Ω) (i : L →ₐ[F] Ω) :
    coord x.val (g.representative i).val = coord x.val i := by
  by_cases h : i ∈ g.pos
  · simp [Gauge.representative, h]
  · rw [Gauge.representative, dite_eq_right h]
    exact congrArg (fun a => coord a i) (show opposite τ x.val = x.val from x.property)

/-- Restrict a geometric point constant on pairs to the chosen signs. -/
def pairEquiv : pairs τ Ω ≃* (g.pos → Ωˣ) where
  toFun x i := coord x.val i.val
  invFun f := ⟨coord.symm (fun i => f (g.representative i)), by
    apply coord.injective
    funext i
    exact congrArg f (g.representative_opp hτ i)⟩
  left_inv x := Subtype.ext (coord.injective (funext (coord_representative τ g x)))
  right_inv f := funext fun i => congrArg f (g.representative_val i)
  map_mul' _ _ := rfl

theorem pairEquiv_smul (σ : Gal(Ω/F)) (x : pairs τ Ω) (i : g.pos) :
    pairEquiv τ hτ g (σ • x) i = Units.map σ.toMonoidHom
      (pairEquiv τ hτ g x (g.representative (σ.symm.toAlgHom.comp i.val))) :=
  congrArg (Units.map σ.toMonoidHom) (coord_representative τ g x _).symm

end RootOrbitUnits

namespace RootParameter
variable {W : Type*} [Group W] (p : W →* Gal(Ω/F))

theorem axis_representative (x : pairs τ p) (i : L →ₐ[F] Ω) :
    axis x.val (g.representative i).val = axis x.val i := by
  by_cases h : i ∈ g.pos
  · simp [RootOrbitUnits.Gauge.representative, h]
  · rw [RootOrbitUnits.Gauge.representative, dite_eq_right h]
    exact congrArg (fun a => axis a i) (show opposite τ x.val = x.val from x.property)

/-- Restrict a dual point constant on pairs to the same signs. -/
def pairEquiv : pairs τ p ≃* (g.pos → ℂˣ) where
  toFun x i := axis x.val i.val
  invFun f := ⟨axis.symm (fun i => f (g.representative i)), by
    apply ext
    intro i
    exact congrArg f (g.representative_opp hτ i)⟩
  left_inv x := Subtype.ext (ext (axis_representative τ g p x))
  right_inv f := funext fun i => congrArg f (g.representative_val i)
  map_mul' _ _ := rfl

theorem pairEquiv_smul (w : W) (x : pairs τ p) (i : g.pos) :
    pairEquiv τ hτ g p (w • x) i =
      pairEquiv τ hτ g p x (g.representative (back p w i.val)) :=
  (axis_representative τ g p x _).symm

end RootParameter
end Langlands.Endoscopy.Weighted
