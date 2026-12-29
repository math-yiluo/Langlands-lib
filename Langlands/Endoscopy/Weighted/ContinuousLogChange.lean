import Langlands.Endoscopy.Weighted.WeylContinuousDescent
import Langlands.Endoscopy.Weighted.TorusLogNaturality

/-! # Logarithm changes for continuous Galois classes -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal groupCohomology BrauerComparison TorusCupBoundary

variable {W F Ω : Type} [Group W] [Field F] [Field Ω] [Algebra F Ω] [Algebra.IsIntegral F Ω]
  [MulDistribMulAction W Ωˣ] {π : W →* Gal(Ω/F)}
  (hd : DenseRange π) (ha : ∀ w (m : Ωˣ), π w • m = w • m)
  {U V A B R S : Type*} [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B]
  [CommGroup R] [CommGroup S] {X : TorusComplex W U V} {L : TorusComplex W A B}
  {Y : TorusComplex W R S} {p : L.Map Y} {x : (W → U) × V} {z : (W → R) × S}

/-- Extension tests at the identity embedding of the acting group. -/
abbrev LocalLogs (π : W →* Gal(Ω/F)) (X : TorusComplex W U V) (p : L.Map Y)
    (x : (W → U) × V) (z : (W → R) × S) : Prop :=
  ExtendsAlong π (MonoidHom.id W) X p x z

private theorem change_formula {D D' : TorusCupBoundary X Ωˣ} (e : D.Change D')
    (hx : X.IsCycle x) (g h : W) :
    g • (e.m (x.1 h) * e.l h x.2) / (e.m (x.1 (g * h)) * e.l (g * h) x.2) *
      (e.m (x.1 g) * e.l g x.2) = (D'.cup x / D.cup x) (g,h) := by
  rw [Pi.div_apply, cup, cup, mul_div_mul_comm, e.first, e.second]
  simp only [hx.2.2, hx.2.1, map_mul, map_inv, smul_mul', div_eq_mul_inv, mul_inv, inv_inv]
  calc
    _ = (e.m (x.1 g))⁻¹ * e.m (x.1 g) * (g • e.m (x.1 h) * (e.m (X.act₀ g (x.1 h)))⁻¹ *
        (g • e.l h x.2 * (e.l (g * h) x.2)⁻¹) * e.l g x.2) := by ac_rfl
    _ = (e.l g (X.act₁ h x.2))⁻¹ * e.l g (X.act₁ h x.2) * (g • e.m (x.1 h) *
        (e.m (X.act₀ g (x.1 h)))⁻¹ * (g • e.l h x.2 * (e.l (g * h) x.2)⁻¹) * e.l g x.2) := by
      rw [inv_mul_cancel, inv_mul_cancel]
    _ = _ := by simp only [mul_assoc, mul_left_comm, mul_comm]

namespace LocalLogs
variable (r : LocalLogs π X p x z) (hx : X.IsCycle x) (hz : Y.IsCycle z)
  (E : TorusLogCup X p Ωˣ) (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁)

/-- The continuous H² value, using the pointwise choice of logarithm. -/
def value (hd : DenseRange π) (ha : ∀ w (m : Ωˣ), π w • m = w • m) :
    continuousUnitCohomology F Ω 2 :=
  (r.square hx hz h₀ h₁ E).unitClass hd ha
    ((E.boundary (TorusLogCup.lift h₀ h₁ z) hz).cup_cycle hx)

/-- Compute the value using any logarithm extending locally constantly,
with any pointwise presentation of its factor set. -/
theorem of_log (t : TorusLogarithm p z) (ht : ExtendsLocally π t.l)
    {a : W × W → Ωˣ} (k : ExtendsLocally (Prod.map π π) a) (ca : IsMulCocycle₂ a)
    (he : (E.boundary t hz).cup x = a) :
    k.unitClass hd ha ca = r.value hx hz E h₀ h₁ hd ha := by
  let s := TorusLogCup.lift h₀ h₁ z
  let e := E.change s hz t
  have hdiff : ExtendsLocally π (s.diff₀ t) := by
    apply ExtendsLocally.of_injective Subtype.val Subtype.val_injective
    exact ht.comp₂ (r.logarithm h₀ h₁) (· / ·)
  have hv : ExtendsLocally π (fun g => e.m (x.1 g) * e.l g x.2) :=
    (r.first.comp e.m).comp₂ (hdiff.comp₂ (r.geo₁ x.2) (fun b v => E.right b v)) (· * ·)
  refine ExtendsLocally.unitClass_eq hd ha k (r.square hx hz h₀ h₁ E) ca
    ((E.boundary s hz).cup_cycle hx) hv ?_
  intro g h
  rw [← he]
  exact change_formula e hx g h

/-- A total dual boundary changes the logarithm by the corresponding
logarithmic boundary, leaving its factor set pointwise unchanged. -/
theorem dual_boundary (v : R) (hz' : Y.IsCycle (z * Y.boundary v))
    (r' : LocalLogs π X p x (z * Y.boundary v)) :
    r.value hx hz E h₀ h₁ hd ha = r'.value hx hz' E h₀ h₁ hd ha := by
  obtain ⟨a,rfl⟩ := h₀ v
  let t := TorusLogCup.lift h₀ h₁ z
  have ht : ExtendsLocally π (t.shift a).l :=
    (r.logarithm h₀ h₁).comp₂ (r.log₀ a) (fun b c => b * (a⁻¹ * c))
  exact of_log hd ha r' hx hz' E h₀ h₁ (t.shift a) ht (r.square hx hz h₀ h₁ E)
    ((E.boundary t hz).cup_cycle hx) (E.cup_shift t hz a hz' x)

/-- The geometric boundary has an explicit primitive evaluated on the
fixed translating element. Its extension uses the action on this element. -/
theorem geometric_boundary (u : U) (hx' : X.IsCycle (x * X.boundary u))
    (r' : LocalLogs π X p (x * X.boundary u) z) :
    r'.value hx' hz E h₀ h₁ hd ha = r.value hx hz E h₀ h₁ hd ha := by
  let t := TorusLogCup.lift h₀ h₁ z
  let D := E.boundary t hz
  have hb : ExtendsLocally π (t.b hz) := by
    apply ExtendsLocally.of_injective Subtype.val Subtype.val_injective
    exact (r.log₁ t.s).comp₂ (r.logarithm h₀ h₁) (fun a b => a / t.s / L.d b)
  have hv : ExtendsLocally π (fun g => (D.b g u)⁻¹) :=
    hb.comp₂ (r.geo₀ u) (fun b a => (E.left b a)⁻¹)
  refine ExtendsLocally.unitClass_eq hd ha (r'.square hx' hz h₀ h₁ E) (r.square hx hz h₀ h₁ E)
    (D.cup_cycle hx') (D.cup_cycle hx) hv ?_
  intro g h
  change g • (D.b h u)⁻¹ / (D.b (g * h) u)⁻¹ * (D.b g u)⁻¹ =
    D.cup (x * X.boundary u) (g,h) / D.cup x (g,h)
  rw [D.cup_mul, Pi.mul_apply, mul_div_cancel_left]
  change g • (D.b h u)⁻¹ / (D.b (g * h) u)⁻¹ * (D.b g u)⁻¹ =
    D.b g (u⁻¹ * X.act₀ h u) * D.c g h (X.d u)
  rw [D.first, smul_inv', div_inv_eq_mul, map_mul, map_inv]
  rw [mul_right_comm (D.b g (X.act₀ h u)), mul_comm _ (g • D.b h u),
    inv_mul_cancel_left]
  ac_rfl

theorem congr {x' : (W → U) × V} {z' : (W → R) × S} (r' : LocalLogs π X p x' z')
    (hx' : X.IsCycle x') (hz' : Y.IsCycle z') (h : x = x') (k : z = z') :
    r.value hx hz E h₀ h₁ hd ha = r'.value hx' hz' E h₀ h₁ hd ha := by
  subst x' z'
  rfl

variable {U' V' A' B' R' S' : Type*} [CommGroup U'] [CommGroup V'] [CommGroup A']
  [CommGroup B'] [CommGroup R'] [CommGroup S'] {X' : TorusComplex W U' V'}
  {L' : TorusComplex W A' B'} {Y' : TorusComplex W R' S'} {p' : L'.Map Y'}
  {y : (W → U') × V'} {w : (W → R') × S'}
  (E' : TorusLogCup X' p' Ωˣ) (h₀' : Function.Surjective p'.f₀) (h₁' : Function.Surjective p'.f₁)
  (g : X.Map X') (f : Y'.Map Y) (D : TorusLogCup.Adjoint E E' g f)

include D in
/-- Transfer of the continuous class by an adjoint pair on integral periods. -/
theorem adjoint (hw : Y'.IsCycle w) (d : LocalLogs π X p x (f.push w))
    (d' : LocalLogs π X' p' (g.push x) w) :
    d.value hx (f.cycle hw) E h₀ h₁ hd ha = d'.value (g.cycle hx) hw E' h₀' h₁' hd ha := by
  let t := TorusLogCup.lift h₀' h₁' w
  have ht : ExtendsLocally π (D.push t).l := (d'.logarithm h₀' h₁').comp D.log.f₀
  exact (of_log hd ha d hx (f.cycle hw) E h₀ h₁ (D.push t) ht
    (d'.square (g.cycle hx) hw h₀' h₁' E') ((E'.boundary t hw).cup_cycle (g.cycle hx))
    (D.cup t hw x)).symm

end LocalLogs

end Langlands.Endoscopy.Weighted.WeylCup
