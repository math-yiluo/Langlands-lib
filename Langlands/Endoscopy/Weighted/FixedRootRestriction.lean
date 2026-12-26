import Langlands.Endoscopy.Weighted.FixedRootCoordinates
import Langlands.Endoscopy.Weighted.LogGerm.TwistPullback
import Langlands.Endoscopy.Weighted.LeviRootDescent

/-! # Restriction of characters between fixed Levi flats -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InvariantCut
open Classical Module Nonstandard GMFamily LogGerm
open scoped RealInnerProductSpace

universe x y
variable {Γ : Type*} [Group Γ] {D : BasedDatum.{0,x,y}} {σ : Γ →* D.datum.Aut}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)
  {M : Set D.I} {h : InvariantCut σ M} [FiniteDimensional ℝ V]

namespace Characters
variable (L : h.Interval)

/-- The projection killing the relative space restricts absolute characters. -/
theorem projection_image (a : D.X) :
    ((h.fixedSpaces e).relative L)ᗮ.starProjection (image e σ M a).val.val =
      (image e σ L.roots a).val.val := by
  let W := h.fixedSpaces e
  let u := (image e σ M a).val
  let v := (image e σ L.roots a).val
  have hv : v.val ∈ (W.relative L)ᗮ :=
    Submodule.le_orthogonal_orthogonal (W.flat L) v.property |>
      Submodule.orthogonal_le (show W.relative L ≤ (W.flat L)ᗮ from inf_le_right)
  have hd : u.val - v.val ∈ W.relative L := by
    refine ⟨(W.flat ⊥).sub_mem u.property (W.antitone bot_le v.property), ?_⟩
    apply (Submodule.mem_orthogonal' (W.flat L) _).mpr
    intro z hz
    rw [inner_sub_left]
    have hu : ⟪u.val, z⟫ = e z.val (ratMap D.X a) :=
      inner_image e σ M a ⟨z, W.antitone (show ⊥ ≤ L from bot_le) hz⟩
    have hw : ⟪v.val, z⟫ = e z.val (ratMap D.X a) := inner_image e σ L.roots a ⟨z, hz⟩
    rw [hu, hw, sub_self]
  have hz := Submodule.starProjection_orthogonal_apply_eq_zero hd
  rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hv, sub_eq_zero] at hz
  exact hz

variable {I K : Type} [Fintype I] [Fintype K]
  (b : Basis I ℤ (lattice e σ M)) (c : Basis K ℤ (lattice e σ L.roots))

private def lift (i : I) := ((restrict e σ M).surjective_rangeRestrict (b i)).choose

/-- Coordinates of the restriction of each source basis element. -/
def matrix (i : I) : K → ℤ := c.repr (image e σ L.roots (lift e b i))

omit [Fintype I] in
theorem projection_basis (i : I) :
    ((h.fixedSpaces e).relative L)ᗮ.starProjection (b i).val.val =
      combine e c (fun k => (matrix e L b c i k : ℝ)) := by
  have he : image e σ M (lift e b i) = b i :=
    ((restrict e σ M).surjective_rangeRestrict (b i)).choose_spec
  simp only [matrix, combine_repr, ← projection_image e L, he]

theorem projection (α : I → ℤ) :
    ((h.fixedSpaces e).relative L)ᗮ.starProjection (combine e b (fun i => (α i : ℝ))) =
      combine e c (fun k => (pullChar (matrix e L b c) α k : ℝ)) := by
  change ((h.fixedSpaces e).relative L)ᗮ.starProjection (∑ i, (α i : ℝ) • (b i).val.val) = _
  rw [map_sum]
  simp only [map_smul, projection_basis e L b c, combine, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.smul_sum, smul_smul, pullChar, Int.cast_sum, Int.cast_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem pull_image (a : D.X) :
    pullChar (matrix e L b c) (b.repr (image e σ M a)) = c.repr (image e σ L.roots a) := by
  have hproj := projection e L b c (b.repr (image e σ M a))
  rw [combine_repr, projection_image, ← combine_repr e c] at hproj
  have he := combine_injective e c hproj.symm
  funext k
  exact_mod_cast congrFun he k

variable (hr : IsRootSet (relativeRoots e σ Set.univ))

section
attribute [-instance] Fintype.decidablePiFintype

omit [Fintype K] in
private theorem lift_root {α : I → ℤ} (hα : α ∈ (h.rootCoordinates e b hr).characters) :
    ∃ i : D.I, α = b.repr (image e σ M (D.datum.root i)) := by
  obtain ⟨r, hr', rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hα).2
  obtain ⟨i, _, rfl⟩ := (mem_relativeRoots e (S := Set.univ)).mp hr'
  exact ⟨i, label_relativeRoot e b i⟩

/-- A nonzero restriction belongs to the actual list of the second center. -/
theorem pull_mem {α : I → ℤ} (hα : α ∈ (h.rootCoordinates e b hr).characters)
    (hne : combine e c (fun k => (pullChar (matrix e L b c) α k : ℝ)) ≠ 0) :
    pullChar (matrix e L b c) α ∈ (L.cut.rootCoordinates e c hr).characters := by
  obtain ⟨i, rfl⟩ := lift_root e b hr hα
  rw [pull_image] at hne ⊢
  apply Finset.mem_erase.mpr
  constructor
  · intro he
    apply hne
    rw [he]
    simp only [Pi.zero_apply, Int.cast_zero]
    exact map_zero (combine e c)
  · apply Finset.mem_image.mpr
    exact ⟨relativeRoot e σ i, (mem_relativeRoots e (S := Set.univ)).mpr
      ⟨i, Set.mem_univ _, rfl⟩, label_relativeRoot e c i⟩

end
end Characters

open Characters Unramified OrbitalGerm Langlands.Endoscopy.SimultaneousTransfer
universe t u v
variable {I : Type} [Fintype I] (b : Basis I ℤ (lattice e σ M))
  (hr : IsRootSet (relativeRoots e σ Set.univ)) {A : Tests.{u,v}}
  (P : (h.rootCoordinates e b hr).Row A)
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {shift : Torus F I → Module.End ℂ (Dist A)} {γ : Dist A} {L : h.Interval}
  (Q : WeightedDescent.InducedFamily (W := P.descent) shift γ L)
  (c : Basis Q.K ℤ (lattice e σ L.roots))
  (ht : Q.t = LogGerm.torusMap (matrix e L b c))
  (hs : Q.roots = (L.cut.rootCoordinates e c hr).characters)

include ht hs in
theorem partner_characters :
    ∀ R B, P.flatData.D.d R L B ≠ 0 → ∀ α ∈ P.descent.diagram.roots B,
      ∃ β ∈ Q.roots, ∀ a, eval α (Q.t a) = eval β a := by
  apply P.avoid Q
  intro α ha hp
  refine ⟨pullChar (matrix e L b c) α, ?_, fun a => ?_⟩
  · rw [hs]
    apply pull_mem e L b c hr ha
    rw [← projection]
    exact hp
  · rw [ht, eval_torusMap]

/-- Group the indices of the first list by equality of their restricted
characters. The trivial restriction, when present, is retained. -/
def images (R : h.Interval) (d : (Q.K → ℤ) → ℝ) : P.Images Q R := by
  let f (i : P.InLevi γ R) := pullChar (matrix e L b c) (P.chars γ R i)
  refine {
    Ω' := ↥(Finset.univ.image f)
    q := fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
    ψ := Subtype.val
    vector := combine e c
    d := fun j => d j.val
    mem := ?_
    project := fun i => projection e L b c (P.chars γ R i)
    restrict := ?_ }
  · intro j hj
    rw [hs]
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp j.property
    change combine e c (fun k => (j.val k : ℝ)) ≠ 0 at hj
    rw [← hi] at hj ⊢
    exact pull_mem e L b c hr (P.mem γ i.val) hj
  · intro i _ a
    rw [ht]
    exact eval_torusMap (matrix e L b c) (P.chars γ R i) a

end Langlands.Endoscopy.Weighted.InvariantCut
