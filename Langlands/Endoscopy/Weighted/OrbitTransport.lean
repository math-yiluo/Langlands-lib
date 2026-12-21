import Langlands.Endoscopy.Weighted.LieOrbitFactor

/-! # Transport to a common Lie orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LieOrbitFactor

open StableOrbit TwistedConjugacy LocalDuality

variable {Γ S S' V V' A A' : Type*} [Group Γ] [TopologicalSpace Γ]
  [Group S] [Group S'] [MulDistribMulAction Γ S] [MulDistribMulAction Γ S']
  [MulAction Γ V] [MulAction S V] [SMulDistribClass Γ S V]
  [MulAction Γ V'] [MulAction S' V'] [SMulDistribClass Γ S' V']
  {x : MulAction.fixedPoints Γ V} {x' : MulAction.fixedPoints Γ V'}
  [CommGroup A] [MulDistribMulAction Γ A] [CommGroup A'] [MulDistribMulAction Γ A']
  {d : LieOrbitFactor S x A} {d' : LieOrbitFactor S' x' A'}

/-- An equivariant map of pointed spaces relative to a rational group homomorphism. -/
structure Transport (d : LieOrbitFactor S x A) (d' : LieOrbitFactor S' x' A') where
  group : S →* S'
  point : V → V'
  rational : ∀ (σ : Γ) g, group (σ • g) = σ • group g
  fixed : ∀ (σ : Γ) v, point (σ • v) = σ • point v
  action : ∀ g v, point (g • v) = group g • point v
  origin : point x.val = x'.val

namespace Transport
variable (T : Transport d d')

theorem point_smul (g : S) : T.point (g • x.val) = T.group g • x'.val := by
  rw [T.action, T.origin]

/-- The induced map of stabilizers. -/
def stabilizer : isotropy S x →* isotropy S' x' :=
  (T.group.comp (isotropy S x).subtype).codRestrict _ fun g => by
    change T.group g.val • x'.val = x'.val
    rw [← T.point_smul, show g.val • x.val = x.val from g.property, T.origin]

/-- Transport of the abelian coefficient groups via the isotropy identifications. -/
def coeff : A →* A' := d'.e.toMonoidHom.comp (T.stabilizer.comp d.e.symm.toMonoidHom)

theorem coeff_apply (a : isotropy S x) : T.coeff (d.e a) = d'.e (T.stabilizer a) := by
  change d'.e (T.stabilizer (d.e.symm (d.e a))) = _
  rw [MulEquiv.symm_apply_apply]

theorem coeff_action (σ : Γ) (a : A) : T.coeff (σ • a) = σ • T.coeff a := by
  obtain ⟨b, rfl⟩ := d.e.surjective a
  rw [← d.he, T.coeff_apply, T.coeff_apply, ← d'.he]
  exact congrArg d'.e (Subtype.ext (T.rational σ b.val))

/-- Transport a geometric element whose translate of the base is rational. -/
def move (g : Transporter S x) : Transporter S' x' :=
  ⟨T.group g.val, fun σ => by rw [← T.point_smul, ← T.fixed, g.property σ]⟩

/-- Naturality at the level of locally constant cohomology classes. -/
theorem class_move (g : Transporter S x) :
    d'.classOf (T.move g) = mapContinuousH1 T.coeff T.coeff_action (d.classOf g) := by
  apply Subtype.ext
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  change d'.e ((transporterCocycle S' x' (T.move g)).val σ) =
    T.coeff (d.e ((transporterCocycle S x g).val σ))
  rw [T.coeff_apply]
  apply congrArg d'.e
  apply Subtype.ext
  change (T.group g.val)⁻¹ * (σ • T.group g.val) = T.group (g.val⁻¹ * (σ • g.val))
  rw [map_mul, map_inv, T.rational]

/-- Pullback of the endoscopic character along the induced map of tori. -/
def PullsCharacter : Prop := d'.χ.comp (mapContinuousH1Hom T.coeff T.coeff_action) = d.χ

/-- The ratio of the factors on the stable orbit is determined at the base. -/
theorem factor_mul (hc : T.PullsCharacter) (g : Transporter S x) :
    d'.factor (T.point (g.val • x.val)) * (d.base : ℂ) =
      d.factor (g.val • x.val) * (d'.base : ℂ) := by
  have h : T.point (g.val • x.val) = (T.move g).val • x'.val := T.point_smul _
  have hχ : d'.χ (d'.classOf (T.move g)) = d.χ (d.classOf g) := by
    rw [T.class_move]
    exact DFunLike.congr_fun hc _
  rw [h, factor_smul, factor_smul, value, value, hχ, Units.val_mul, Units.val_mul]
  ring

theorem factor_eq (hc : T.PullsCharacter) (hb : d'.base = d.base) (g : Transporter S x) :
    d'.factor (T.point (g.val • x.val)) = d.factor (g.val • x.val) := by
  have h := T.factor_mul hc g
  rw [hb] at h
  exact mul_right_cancel₀ (Units.ne_zero _) h

end Transport
end Langlands.Endoscopy.Weighted.LieOrbitFactor
