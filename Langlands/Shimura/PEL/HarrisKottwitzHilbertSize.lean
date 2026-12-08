import Langlands.Shimura.PEL.HarrisNormOneTemperedUniverse
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Logic.Small.Basic

/-! # The size of an irreducible Harris Hilbert realization -/

noncomputable section

open Algebra NumberField
open scoped InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

/-- The orbit coefficients of a single nonzero bounded functional embed a topologically
irreducible Hilbert realization into the function space on its group. -/
theorem IsTopologicallyIrreducible.small_hilbertSpace {G V : Type*} [Group G] [Small.{0} G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {π : G →* (V →L[ℂ] V)}
    (hπ : IsTopologicallyIrreducible π) : Small.{0} V := by
  let : Nontrivial V := hπ.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let ℓ := innerSL ℂ v
  let N := ⨅ g : G, (ℓ.comp (π g)).ker
  have hclosed : IsClosed (N : Set V) := by
    change IsClosed (↑(⨅ g : G, (ℓ.comp (π g)).ker) : Set V)
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun g => (ℓ.comp (π g)).isClosed_ker
  have hmem (x : V) : x ∈ N ↔ ∀ g, ℓ (π g x) = 0 := by
    rw [Submodule.mem_iInf]
    rfl
  have hinv (g : G) (x : V) (hx : x ∈ N) : π g x ∈ N := by
    apply (hmem _).mpr
    intro k
    change ℓ ((π k * π g) x) = 0
    rw [← map_mul]
    exact (hmem x).mp hx (k * g)
  have hvN : v ∉ N := by
    intro h
    apply hv
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have hzero := (hmem v).mp h 1
    rw [map_one] at hzero
    exact hzero
  have hN : N = ⊥ := (hπ.2 N hclosed hinv).resolve_right (fun h => hvN (by
    rw [h]
    exact Submodule.mem_top))
  apply small_of_injective (f := fun x g => ℓ (π g x))
  intro x y hxy
  apply sub_eq_zero.mp
  apply (Submodule.mem_bot ℂ).mp
  rw [← hN, hmem]
  intro g
  rw [map_sub, map_sub, sub_eq_zero]
  exact congrFun hxy g

end Langlands.Archimedean

namespace Langlands.Shimura.KottwitzReal.RealRepresentation

universe u v w h j

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}
  (P : RealRepresentation.{u,v,w,h} D C)

variable {H : Type j}

@[instance_reducible]
private def pullbackNormedGroup (e : H ≃ P.Space) : NormedAddCommGroup H := e.normedAddCommGroup

@[instance_reducible]
private def pullbackInnerProduct (e : H ≃ P.Space) :
    letI := pullbackNormedGroup P e
    InnerProductSpace ℂ H :=
  letI := pullbackNormedGroup P e
  let b := e.addEquiv
  letI : Module ℂ H := b.module ℂ
  let nH : NormedSpace ℂ H :=
    { norm_smul_le := fun c x => by
        change ‖b (c • x)‖ ≤ ‖c‖ * ‖b x‖
        rw [show b (c • x) = c • b x from (b.linearEquiv ℂ).map_smul c x]
        exact norm_smul_le c (b x) }
  { toNormedSpace := nH
    inner x y := ⟪e x, e y⟫_ℂ
    norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner (e x)
    conj_inner_symm x y := InnerProductSpace.conj_inner_symm (e x) (e y)
    add_left x y z := by
      change ⟪b (x + y), b z⟫_ℂ = ⟪b x, b z⟫_ℂ + ⟪b y, b z⟫_ℂ
      rw [map_add, inner_add_left]
    smul_left x y c := by
      change ⟪b (c • x), b y⟫_ℂ = (starRingEnd ℂ) c * ⟪b x, b y⟫_ℂ
      rw [show b (c • x) = c • b x from (b.linearEquiv ℂ).map_smul c x, inner_smul_left] }

private def pullbackIsometry (e : H ≃ P.Space) :
    letI := pullbackNormedGroup P e
    letI := pullbackInnerProduct P e
    H ≃ₗᵢ[ℂ] P.Space :=
  letI := pullbackNormedGroup P e
  letI := pullbackInnerProduct P e
  { e.addEquiv.linearEquiv ℂ with norm_map' := fun _ => rfl }

/-- Realize a Harris representation on an equivalent underlying type, by transporting the
Hilbert structure and conjugating the action. -/
def realizeOn (e : H ≃ P.Space) : RealRepresentation.{u,v,w,j} D C :=
  letI := pullbackNormedGroup P e
  letI := pullbackInnerProduct P e
  letI := (pullbackIsometry P e).toIsometryEquiv.completeSpace
  P.transportIsometry (pullbackIsometry P e).symm

/-- The identification of the transported Hilbert space with the original realization. -/
def realizeOnIsometry (e : H ≃ P.Space) : P.Space ≃ₗᵢ[ℂ] (P.realizeOn e).Space :=
  letI := pullbackNormedGroup P e
  letI := pullbackInnerProduct P e
  (pullbackIsometry P e).symm

/-- The isometry intertwines the full real group actions. -/
theorem realizeOnIsometry_action (e : H ≃ P.Space) (g : D.rationalInvolution.Points ℝ)
    (x : P.Space) :
    P.realizeOnIsometry e (P.action g x) = (P.realizeOn e).action g (P.realizeOnIsometry e x) := by
  exact (Langlands.Archimedean.transportRepresentation_apply_image
    (P.realizeOnIsometry e).toContinuousLinearEquiv P.action g x).symm

end Langlands.Shimura.KottwitzReal.RealRepresentation
