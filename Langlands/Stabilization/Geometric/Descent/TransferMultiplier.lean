import Langlands.Stabilization.Geometric.Descent.DerivedSupport
import Langlands.Stabilization.Geometric.Descent.GermTransport

/-! # Multipliers in stable orbital descent -/

noncomputable section

open CategoryTheory Langlands.Global Langlands.GroupScheme Langlands.QuotientIntegration
  Langlands.TraceFormula MeasureTheory Filter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.Transfer

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {S : Finset (Place F)}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {T : GeometricTests ζ S}
    {D : DistributionBasis ζ S T} {i : G.Index} {c : ℂ}

/-- The two properties needed of a multiplier through the abelianization.
 Its value on the derived group of the designated component is `c`. -/
structure SliceMultiplier (Z : GlobalCentralTorus G) (S : Finset (Place F)) (i : G.Index)
    (c : ℂ) where
  value : G.Points S → ℂ
  stable : ∀ x y, Z.StableRelated x y → value x = value y
  derived : ∀ x : G.ComponentPoints S (G.indices S i),
    (∀ v : S, x v ∈ (derivedSubgroup ((G.localGroup v.val).component (G.indices S i v)).G).carrier
      (Over.mk (𝟙 _))) → value ⟨_, x⟩ = c

namespace SliceMultiplier

variable (m : SliceMultiplier Z S i c)

/-- Only require the pointwise product to be a test for the argument in question. -/
def Acts (f g : T.space) : Prop := ∀ x,
  g.val x = m.value (GeometricTests.forgetHeight Z S x) * f.val x

variable {m} {f g : T.space}

theorem Acts.restrict (h : m.Acts f g) {R : DerivedSource G i S} (L : R.Restriction T) :
    L.restrict g = c • L.restrict f := by
  apply Subtype.ext
  funext y
  obtain ⟨x, rfl⟩ := R.point_surjective y
  change (L.restrict g).val (R.point x) = c * (L.restrict f).val (R.point x)
  rw [L.values, L.values, h]
  exact congrArg (· * _) (m.derived _ ((R.mem_range _).mp ⟨x, rfl⟩))

theorem Acts.label (B : DerivedBasis D) {m : SliceMultiplier Z S B.i c}
    (h : m.Acts f g) (b : ↥D.Δunip) (hb : b ∈ B.labels) :
    D.endoscopic b.val g = c * D.endoscopic b.val f := by
  obtain ⟨u, _, he⟩ := (show D.endoscopic b.val ∈ B.image from hb)
  rw [← he]
  change u.val (B.restriction.restrict g) = c * u.val (B.restriction.restrict f)
  rw [h.restrict B.restriction, map_smul, smul_eq_mul]

attribute [local instance] GeometricTests.partTopology

private theorem conjugate_mem {p : G.Points S} (a : RegularPoint ζ p)
    (N : D.RegularNormalization) (b : ↥a.stable.orbits)
    (t : Z.domain S ((N.lifts a.stable).component b)) :
    (⟨_, (t⁻¹ * (N.lifts a.stable).point b * t).val⟩ : G.Points S) ∈ b.val.val := by
  rw [← (a.ratio_spec N b).represents]
  refine ⟨1, t⁻¹, ?_⟩
  simp

theorem Acts.regular (h : m.Acts f g) {p : G.Points S} (a : RegularPoint ζ p)
    (N : D.RegularNormalization) :
    a.form D .stable g = m.value p * a.form D .stable f := by
  have hi (b : ↥a.stable.orbits) :
      (N.lifts a.stable).value b g = m.value p * (N.lifts a.stable).value b f := by
    unfold DistributionBasis.RegularLifts.value OrbitalLift.value orbitalIntegral twistedOrbitalIntegral
    rw [← integral_const_mul]
    congr 1
    funext q
    refine Quotient.inductionOn q fun t => ?_
    change g.val _ = m.value p * f.val _
    rw [h, MonoidHom.id_apply]
    exact congrArg (· * _) (m.stable _ _ (a.stable.related _ b.property _
      (conjugate_mem a N b t) _ a.orbit.property _ a.mem))
  apply mul_left_cancel₀ (Units.ne_zero (a.ratio N))
  rw [← a.integral_eq N, mul_left_comm, ← a.integral_eq N]
  simp only [RegularPoint.integral, hi, Finset.mul_sum]

variable {H Q : GlobalKGroup F} {q : GlobalCentralExtension H Q}
    {j : H.Indices S} {k : G.Indices S} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {d : LocalDescendant q x k} {χ : q.globalKernel.Character}
    {U : GeometricTests χ S} {A : DistributionBasis χ S U} {J : JordanSlice d χ ζ}

/-- A comparison on regular points gives the singular comparison for every
 stable unipotent label from the derived group. -/
theorem Acts.transport (B : DerivedBasis D) {m : SliceMultiplier Z S B.i c}
    (h : m.Acts f g) (R : J.GermTransport A D .stable) (t : U.space)
    (he : ∀ᶠ a in J.atOne, a.ambient.form A .stable t =
      m.value ⟨k, a.y.val⟩ * a.descendant.form D .stable f)
    (b : ↥D.Δunip) (hb : b ∈ B.labels) :
    R.stable b t = c * D.endoscopic b.val f := by
  have hg : J.ambientGerm A .stable t = J.descendantGerm D .stable g := by
    rw [J.germ_eq_iff]
    exact he.mono fun a ha => ha.trans (h.regular a.descendant R.descendant).symm
  unfold JordanSlice.GermTransport.stable
  exact (R.transport_eval _ hg).trans (h.label B b hb)

end SliceMultiplier

end Langlands.Stabilization.Geometric.Descent.Transfer
