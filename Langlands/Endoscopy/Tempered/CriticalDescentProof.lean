import Langlands.Endoscopy.Tempered.CriticalDescentStatement

/-! # Choice and descent of the ordinary comparison fibres at a critical lift -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open MokComponents WeakGlobalization Generic Parameter Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global Coefficient
open Langlands.Global Langlands.Global.AdelicFunctoriality

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ M
open FibreComparison Global.HeckeData

namespace CriticalRow

private theorem closed_torus {k : ℕ} {T : Subgroup (ComplexGL k)} (c : TorusChart T) :
    IsClosed (T : Set (ComplexGL k)) := by
  apply isClosed_of_closure_subset
  intro x hx
  apply c.closed
  intro p hp
  have h : Continuous (fun y : ComplexGL k =>
      MvPolynomial.eval (fun ij => y.val ij.1 ij.2) p) :=
    (MvPolynomial.continuous_eval p).comp (show Continuous
      (fun (y : ComplexGL k) (ij : Fin k × Fin k) => y.val ij.1 ij.2) from
        continuous_pi fun ij => Units.continuous_val.matrix_elem ij.1 ij.2)
  exact closure_minimal (t := {y : ComplexGL k |
    MvPolynomial.eval (fun ij => y.val ij.1 ij.2) p = 0})
    (fun y hy => hp y hy) (isClosed_eq h continuous_const) hx

/-- In the abelian identity component the torus normalizer is the whole component.
Finiteness of the normalizer quotient makes the torus open there. -/
private theorem chart_of_comm {k : ℕ} {G : Subgroup (ComplexGL k)}
    (enumerate : SigmaEnumerations) (red : Reductive G)
    (comm : ∀ x ∈ neutral G, ∀ y ∈ neutral G, x * y = y * x) :
    Nonempty (TorusChart (neutral G)) := by
  have union : ComponentUnion G (neutral G) := by
    constructor
    · rintro x ⟨z, _, rfl⟩
      exact z.property
    · intro x hx y hy
      have h := (neutral G).mul_mem hy hx
      change y * x⁻¹ * x ∈ neutral G at h
      rwa [inv_mul_cancel_right] at h
  obtain ⟨D⟩ := (enumerate G red _ union).1
  let T := D.base.T
  have closed : IsClosed (T : Set (ComplexGL k)) := closed_torus D.base.chart
  let _ := D.finite
  let J := {j : D.W // D.rep j ∉ T}
  let U := ⋃ j : J, {x : ComplexGL k | (D.rep j.val)⁻¹ * x ∈ T}
  have hU : IsClosed U := isClosed_iUnion_of_finite fun j =>
    closed.preimage (continuous_const.mul continuous_id)
  have cover : (neutral G : Set (ComplexGL k)) ⊆ (T : Set (ComplexGL k)) ∪ U := by
    intro x hx
    have norm : x ∈ Subgroup.normalizer (T : Set _) := by
      rw [Subgroup.mem_normalizer_iff]
      intro y
      constructor
      · intro hy
        rwa [comm x hx y (D.base.le hy), mul_inv_cancel_right]
      · intro hy
        have he := comm x hx _ (D.base.le hy)
        rw [inv_mul_cancel_right, mul_left_cancel_iff] at he
        rwa [he] at hy
    obtain ⟨j, hj, _⟩ := D.complete x hx norm
    by_cases h : D.rep j ∈ T
    · left
      have m := T.mul_mem h hj
      rwa [mul_inv_cancel_left] at m
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩)
  have connected : IsPreconnected (neutral G : Set (ComplexGL k)) :=
    (isPreconnected_connectedComponent (x := (1 : G))).image Subtype.val continuous_subtype_val.continuousOn
  have eq : neutral G = T := by
    refine le_antisymm ?_ D.base.le
    intro x hx
    by_contra h
    have hu : x ∈ U := (cover hx).resolve_left h
    obtain ⟨y, _, ht, hy⟩ := isPreconnected_closed_iff.mp connected _ _ closed hU cover
      ⟨1, (neutral G).one_mem, T.one_mem⟩ ⟨x, hx, hu⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    have m := T.mul_mem hj (T.inv_mem ht)
    rw [mul_inv_cancel_right] at m
    exact j.property (T.inv_mem_iff.mp m)
  rw [eq]
  exact ⟨D.base.chart⟩

private theorem rotations_commute {W : Type U₁} [Group W] {L : MatrixLGroup W}
    {P : Type V₁} [Group P] {ψ : ParameterImage L P} {Index : Type I} [Fintype Index]
    {S : Signs Index} {d : Determinants S ψ} (r : Rotations d)
    (B : Barred ψ.centralizer (fixedG L.untwisted)) :
    ∀ x ∈ neutral B.group, ∀ y ∈ neutral B.group, x * y = y * x := by
  have lift : ∀ x ∈ neutral B.group, ∃ z, (B.proj (r.rot z)).val = x := by
    rintro x ⟨a, ha, rfl⟩
    rw [← B.component_image] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    rw [← d.kernel, ← r.image] at hb
    obtain ⟨z, rfl⟩ := hb
    exact ⟨z, rfl⟩
  intro x hx y hy
  obtain ⟨z, rfl⟩ := lift x hx
  obtain ⟨t, rfl⟩ := lift y hy
  change (B.proj (r.rot z) * B.proj (r.rot t)).val =
    (B.proj (r.rot t) * B.proj (r.rot z)).val
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm z t]

end CriticalRow

set_option maxHeartbeats 1500000 in
theorem criticalDescent :
    CriticalDescentStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      U₁,V₁,M} := by
  intro fibres torus rank cover fixed parameter h P E Z Idx H D C' V₀ _ _ N a₀ J e R₀ _ ξ A T ψ X exc
  have reg : E.regime = .regular → Nonempty (TorusChart (neutral X.barred.group)) := by
    intro hr
    obtain ⟨r⟩ := (T.regular hr).2
    exact CriticalRow.chart_of_comm h.1 X.barred.reductive
      (CriticalRow.rotations_commute r X.barred)
  have one : E.regime ≠ .regular → Nonempty (RankOneBlock X.barred.group) := by
    intro he
    obtain ⟨M⟩ := exc he
    obtain ⟨R, _⟩ := cover M X.barred
    exact ⟨R⟩
  have fin : Finite X.barred.Components := by
    let _ := X.components.finite
    exact Finite.of_surjective _ (ψ.barredEquiv X.barred).surjective
  have cases := (em (E.regime = .regular)).imp reg one
  have pick := fibres.1 h.1 torus rank X.barred fin cases
  choose W good using fun x => pick (ψ.barredEquiv X.barred x)
  refine ⟨reg, one, W, good, ?_⟩
  intro op endo hs F products stable
  exact fibres.2 fixed parameter (Z := H.Y e.val) X F hs (fun x => ⟨good x, products x⟩) stable

end Langlands.Endoscopy.Tempered
