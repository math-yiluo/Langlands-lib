import Langlands.Stabilization.Global.SimpleClassical
import Langlands.Endoscopy.Classical.TitsEvenEpsilonProof
import Langlands.Endoscopy.Classical.TitsEvenFullTopology

/-! # Signed block changes on the auxiliary regular locus -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands Langlands.Endoscopy Langlands.Endoscopy.ClassicalTits
open Langlands.Endoscopy.SimultaneousTransfer
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
  Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
  Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Global
universe u w
open SimpleClassical

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {Z : LocalFamily.{u,w} k} {e : Z.Ell}
  {M G : Type u} [Group M] [Group G]
  {i : rationalPoints (Z.upper e).H ≃* M} {R : M → M → Prop}

private theorem orbit_closure (j : M →* G) (step : ∀ x y, R x y → IsConj (j x) (j y))
    {x y : M} (h : Relation.EqvGen R x y) : IsConj (j x) (j y) := by
  induction h with
  | rel x y r => exact step x y r
  | refl x => exact IsConj.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk

private theorem from_charts (rational : SimpleRationalStatement.{u,u,w})
    (A : Charts Z e i R) (j : M →* G) (hj : Function.Injective j)
    (components : Function.Surjective (j.comp i.toMonoidHom) ∨
      ∃ ε, (Z.sym (Z.top e)).Represents (j.comp i.toMonoidHom) ε ∧
        ∀ g : G, g ∉ (j.comp i.toMonoidHom).range → g * ε⁻¹ ∈ (j.comp i.toMonoidHom).range)
    (step : ∀ x y, R x y → IsConj (j x) (j y)) : Z.SimpleGeometry e := by
  obtain ⟨cover, criterion⟩ := rational (F := k) (G := G)
  let ρ := j.comp i.toMonoidHom
  apply criterion Z e ρ
  refine ⟨hj.comp i.injective, A.ordinary, A.central, A.top,
    cover _ _ ρ ?_ components, A.relevant, A.lower, ?_, ?_⟩
  · obtain ⟨c, hc, hw, action⟩ := A.identity
    exact ⟨c, hc, hw, fun x => by rw [action, inv_one, one_mul, mul_one]⟩
  · intro s t h x
    exact orbit_closure j step (A.repeated s t h x)
  · intro s c hc
    obtain ⟨hw, act⟩ := A.action s c hc
    exact ⟨hw, fun x => orbit_closure j step (act x)⟩

private theorem connected_charts (rational : SimpleRationalStatement.{u,u,w})
    (A : Charts Z e i R) (step : ∀ x y, R x y → IsConj x y) : Z.SimpleGeometry e :=
  from_charts rational A (MonoidHom.id M) Function.injective_id (.inl i.surjective) step

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (δ : F.Carrierˣ)

private theorem componentsSO (i : rationalPoints (Z.upper e).H ≃* EvenOrthogonal.MatrixModel.points m δ)
    (H : Reflection F Z e m δ i) :
    let ρ := (Subgroup.inclusion (Even.points_le_fullPoints F m δ)).comp i.toMonoidHom
    ∃ ε, (Z.sym (Z.top e)).Represents ρ ε ∧
      ∀ g : Even.fullPoints m δ, g ∉ ρ.range → g * ε⁻¹ ∈ ρ.range := by
  intro ρ
  obtain ⟨ε, he, hne, hsq, _, _⟩ := Even.epsilon.{u,u} F m δ
  obtain ⟨c, hc, hw, heq⟩ := H
  refine ⟨ε, ⟨c, hc, hw, ?_⟩, ?_⟩
  · intro x
    apply (eq_mul_inv_iff_mul_eq).mpr
    apply Subtype.ext
    apply Units.ext
    change (i (c.I.map x)).val.val * ε.val.val = ε.val.val * (i x).val.val
    rw [he, heq]
  · have hrange : ρ.range = Even.special m δ := by
      unfold ρ
      rw [MonoidHom.range_comp, i.toMonoidHom.range_eq_top_of_surjective i.surjective,
        Subgroup.map_top, Subgroup.inclusion_range]
      rfl
    rw [hrange]
    intro g hg
    -- Invert the left coset calculation at g⁻¹ to get the required right coset.
    have hg' : g⁻¹ ∉ Even.special m δ := mt (Even.special m δ).inv_mem_iff.mp hg
    have h := (Even.reflection hne hsq).coset g⁻¹ hg'
    simpa only [mul_inv_rev, inv_inv] using (Even.special m δ).inv_mem h

/-- Apply the signed orbit formulas to the repeated charts and the actions on pairs. -/
theorem simpleClassical : SimpleClassicalStatement.{u,w} := by
  intro orbit rational k _ _ _ _ Z e p _ F
  obtain ⟨split, unitary, orthogonal⟩ := orbit F
  refine ⟨?_, ?_, ?_⟩
  · intro b n i A
    apply connected_charts rational A
    rintro _ _ ⟨c,d,B,_,x,y⟩
    exact (split b n c d B).choose_spec x y
  · intro E _ _ b n
    obtain ⟨φ, reads, action⟩ := unitary E b n
    refine ⟨φ, reads, fun i A => connected_charts rational A ?_⟩
    rintro _ _ ⟨c,d,B,_,x,y⟩
    exact (action c d B).choose_spec x y
  · intro m δ i A outer
    apply from_charts rational A (Subgroup.inclusion (Even.points_le_fullPoints F m δ))
      (Subgroup.inclusion_injective _) (.inr (componentsSO F m δ i outer))
    intro x y r
    suffices OrthogonalOrbit x y by
      obtain ⟨g, hg⟩ := this
      exact isConj_iff.mpr ⟨g, Subtype.ext hg⟩
    cases r with
    | blocks s t hs ht es hes et het B z h x y =>
      have : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
      let K := AlgebraicClosure F.Carrier
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F.Carrier K δ.val)
        (n := 2) (by decide)
      exact ((orthogonal m δ).1 K r hr s t hs ht es hes et het B z).choose_spec x y
    | wings c d w w' es hes et het B x =>
      exact (orthogonal m δ).2 c d w w' es hes et het B x

end Langlands.Stabilization.Global
