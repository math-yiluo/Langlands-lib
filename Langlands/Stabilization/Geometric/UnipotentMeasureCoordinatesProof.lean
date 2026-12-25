import Langlands.Stabilization.Geometric.UnipotentMeasureCoordinates

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

/-- Place one orbital measure in the subspace indexed by `p` and compute
its coordinates there. -/
private theorem unipotent_lift_vector {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {B : Type t}
    (P : D.UnipotentLifts B) (p : ζ.Part S) (hp : ζ.IsUnipotentPart S p) (b : B) :
    ∃ d : D.U p, (∀ f : T.space, d.val f = OrbitalLift.value (P.measure b) f) ∧
      ∀ j, (D.A p).repr d j = P.coord ⟨p, j⟩ b := by
  have h : (D.orbital (P.rep b).orbitalClass).1 = p :=
    ((D.mem_Γunip_iff_part _).mp (P.unip b)).unique hp
  obtain ⟨i, hi⟩ : ∃ i, D.orbital (P.rep b).orbitalClass = ⟨p, i⟩ := by
    subst p
    exact ⟨_, rfl⟩
  refine ⟨(P.ratio b : ℂ) • D.A p i, ?_, ?_⟩
  · intro f
    rw [(P.realizes b).value_eq, hi]
    rfl
  · intro j
    simp [DistributionBasis.UnipotentLifts.coord, hi, Finsupp.single_apply]

/-- Coordinate extraction for orbital measures in the identity part. -/
theorem unipotentMeasureCoordinates : UnipotentMeasureCoordinatesStatement.{u,v,w,r,t} := by
  intro F _ _ G Z ζ S T D B _ P a p hp
  choose v hv hc using unipotent_lift_vector P p hp
  let z : D.U p := ∑ b, a b • v b
  have hz (f : T.space) : z.val f = ∑ b, a b * OrbitalLift.value (P.measure b) f := by
    simp only [z, Submodule.coe_sum, LinearMap.sum_apply, Submodule.coe_smul_of_tower,
      LinearMap.smul_apply, hv, smul_eq_mul]
  have hcoord (j : D.gamma p) : (D.A p).repr z j = ∑ b, a b * P.coord ⟨p, j⟩ b := by
    simp only [z, map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, hc, smul_eq_mul]
  have h (d : D.U p) : (∀ f : T.space, d.val f = ∑ b, a b * OrbitalLift.value (P.measure b) f) ↔
      ∀ j, (D.A p).repr d j = ∑ b, a b * P.coord ⟨p, j⟩ b := by
    simp only [← hz, ← hcoord]
    constructor
    · intro he
      have e : d = z := Subtype.ext (LinearMap.ext he)
      exact fun j => by rw [e]
    · intro he
      have e : d = z := (D.A p).repr.injective (Finsupp.ext he)
      exact fun f => by rw [e]
  refine ⟨h, fun C => ?_⟩
  rw [h]
  simp only [CoefficientFamilies.ellipticVector, LinearEquiv.apply_symm_apply]
  constructor
  · rintro h' ⟨q, i⟩ hi
    have e : q = p := ((D.mem_Γunip_iff_part _).mp hi).unique hp
    subst q
    exact h' i
  · exact fun h' i => h' ⟨p, i⟩ ((D.mem_Γunip_iff_part _).mpr hp)

end Langlands.Stabilization.Geometric
