import Langlands.AlgebraicGeometry.PointManifold.Analytic.SubmersionCharts
import Langlands.Geometry.Ehresmann.FibredAtlas
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Submersion charts adapted to an étale boundary -/

noncomputable section

open CategoryTheory Set Topology
open _root_.AlgebraicGeometry
open scoped ContDiff

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology Geometry.Ehresmann

attribute [local instance] rationalSchemeTopology

variable {S Y D : Over (Spec (CommRingCat.of ℂ))} {m r : ℕ}

private abbrev Vec (n : ℕ) := Fin n → ℂ

/-- In submersion coordinates, a closed subscheme étale over the base can be placed at fibre
coordinate zero near each of its complex points. -/
private theorem exists_boundaryChart [SmoothOfRelativeDimension m S.hom]
    (p : Y ⟶ S) [SmoothOfRelativeDimension r p.left]
    (i : D ⟶ Y) [IsClosedImmersion i.left] [Etale (i ≫ p).left]
    (c : PointChart S m) (d : RationalPoint ℂ D) (hd : (d ≫ i) ≫ p ∈ c.source) :
    ∃ φ : OpenPartialHomeomorph (RationalPoint ℂ Y) (Vec m × Vec r),
      d ≫ i ∈ φ.source ∧ IsRegularChart φ ∧
        ∀ x ∈ φ.source, x ≫ p ∈ c.source ∧ (φ x).1 = c.toCoord (x ≫ p) ∧
          (x ∈ range (fun a : RationalPoint ℂ D => a ≫ i) ↔ (φ x).2 = 0) := by
  obtain ⟨ψ, hdψ, hψ, hψ₁⟩ := exists_submersionChart (r := r) p c (d ≫ i) hd
  have hd' : d ≫ (i ≫ p) ∈ c.source := by simpa only [Category.assoc] using hd
  obtain ⟨θ, hdθ, hθ, hθ₁⟩ := exists_submersionChart (r := 0) (i ≫ p) c d hd'
  let j : RationalPoint ℂ D → RationalPoint ℂ Y := fun a => a ≫ i
  obtain ⟨O, hO, hOeq⟩ :=
    (isEmbedding_rationalSchemePointMap ℂ i).isInducing.isOpen_iff.mp θ.open_source
  change j ⁻¹' O = θ.source at hOeq
  let u : Vec m → Vec m × Vec 0 := fun z => (z, 0)
  let B : Set (Vec m) := u ⁻¹' θ.target
  let q : Vec m → RationalPoint ℂ Y := fun z => j (θ.symm (u z))
  let V : Set (Vec m) := B ∩ q ⁻¹' ψ.source
  have hu : ContDiff ℂ 2 u := contDiff_id.prodMk contDiff_const
  have hB : IsOpen B := θ.open_target.preimage hu.continuous
  have hq : ContinuousOn q B :=
    (continuous_rationalSchemePointMap ℂ i).comp_continuousOn
      (θ.continuousOn_invFun.comp hu.continuous.continuousOn fun _ hz => hz)
  have hV : IsOpen V := hq.isOpen_inter_preimage hB ψ.open_source
  have huθ (a : RationalPoint ℂ D) : u (θ a).1 = θ a :=
    Prod.ext rfl (Subsingleton.elim _ _)
  have hqθ {a : RationalPoint ℂ D} (ha : a ∈ θ.source) : q (θ a).1 = j a := by
    change j (θ.symm (u (θ a).1)) = j a
    rw [huθ, θ.left_inv ha]
  have hπq {z : Vec m} (hz : z ∈ V) : (ψ (q z)).1 = z := by
    have ha := θ.map_target hz.1
    have h₁ := (hθ₁ _ ha).2
    rw [θ.right_inv hz.1] at h₁
    exact (hψ₁ _ hz.2).2.trans (by simpa only [q, j, Category.assoc] using h₁.symm)
  let σ : Vec m → Vec r := fun z => (ψ (q z)).2
  have hσ : ContDiffOn ℂ 2 σ V := by
    intro z hz
    have hqReg : RegularC2At q z :=
      ((hθ.regularC2At_symm _ hz.1).comp_contDiffAt hu.contDiffAt).comp_hom i
    exact (hψ.contDiffAt_comp hqReg hz.2).snd.contDiffWithinAt
  let T : Set (Vec m × Vec r) := Prod.fst ⁻¹' V
  have hT : IsOpen T := hV.preimage continuous_fst
  have hσT : ContDiffOn ℂ 2 (σ ∘ Prod.fst) T :=
    hσ.comp contDiff_fst.contDiffOn fun _ hz => hz
  have hsub : ContDiffOn ℂ 2 (fun z : Vec m × Vec r => (z.1, z.2 - σ z.1)) T :=
    contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.sub hσT)
  have hadd : ContDiffOn ℂ 2 (fun z : Vec m × Vec r => (z.1, z.2 + σ z.1)) T :=
    contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.add hσT)
  let τ : OpenPartialHomeomorph (Vec m × Vec r) (Vec m × Vec r) :=
    { toFun := fun z => (z.1, z.2 - σ z.1)
      invFun := fun z => (z.1, z.2 + σ z.1)
      source := T
      target := T
      map_source' := fun _ hz => hz
      map_target' := fun _ hz => hz
      left_inv' := fun z _ => Prod.ext rfl (sub_add_cancel z.2 _)
      right_inv' := fun z _ => Prod.ext rfl (add_sub_cancel_right z.2 _)
      open_source := hT
      open_target := hT
      continuousOn_toFun := hsub.continuousOn
      continuousOn_invFun := hadd.continuousOn }
  refine ⟨(ψ.restrOpen O hO).trans τ, ?_, (hψ.restrOpen O hO).trans hsub hadd, ?_⟩
  · have hdO : j d ∈ O := by rw [← mem_preimage, hOeq]; exact hdθ
    have heq : (ψ (j d)).1 = (θ d).1 :=
      (hψ₁ _ hdψ).2.trans (by simpa only [j, Category.assoc] using (hθ₁ _ hdθ).2.symm)
    change ((j d ∈ ψ.source ∧ j d ∈ O) ∧ (ψ (j d)).1 ∈ V)
    refine ⟨⟨hdψ, hdO⟩, ?_⟩
    rw [heq]
    exact ⟨by change u (θ d).1 ∈ θ.target; rw [huθ]; exact θ.map_source hdθ,
      by change q (θ d).1 ∈ ψ.source; rw [hqθ hdθ]; exact hdψ⟩
  · intro x hx
    change ((x ∈ ψ.source ∧ x ∈ O) ∧ (ψ x).1 ∈ V) at hx
    obtain ⟨⟨hxψ, hxO⟩, hxV⟩ := hx
    refine ⟨(hψ₁ x hxψ).1, (hψ₁ x hxψ).2, ?_⟩
    change x ∈ range j ↔ (ψ x).2 - σ (ψ x).1 = 0
    constructor
    · rintro ⟨a, rfl⟩
      have ha : a ∈ θ.source := by rw [← hOeq]; exact hxO
      have heq : (ψ (j a)).1 = (θ a).1 :=
        (hψ₁ _ hxψ).2.trans (by simpa only [j, Category.assoc] using (hθ₁ _ ha).2.symm)
      change (ψ (j a)).2 - (ψ (q (ψ (j a)).1)).2 = 0
      rw [heq, hqθ ha, sub_self]
    · intro hx₀
      have heq : ψ x = ψ (q (ψ x).1) :=
        Prod.ext (hπq hxV).symm (sub_eq_zero.mp hx₀)
      have hxq := ψ.injOn hxψ hxV.2 heq
      exact ⟨θ.symm (u (ψ x).1), hxq.symm⟩

/-- The complex points over the source of a base point chart have a fibred atlas adapted to the
image of a closed subscheme étale over the base. -/
theorem exists_fibredAtlas_of_etale_boundary [SmoothOfRelativeDimension m S.hom]
    (p : Y ⟶ S) [SmoothOfRelativeDimension r p.left]
    (i : D ⟶ Y) [IsClosedImmersion i.left] [Etale (i ≫ p).left] (c : PointChart S m)
    (hZ : IsClosed (range (fun a : RationalPoint ℂ D => a ≫ i))) :
    ∃ A : Set (OpenPartialHomeomorph (RationalPoint ℂ Y) (Vec m × Vec r)),
      IsFibredAtlas (fun x => c.toCoord (x ≫ p)) (range (fun a : RationalPoint ℂ D => a ≫ i)) A ∧
      (∀ x : RationalPoint ℂ Y, x ≫ p ∈ c.source → ∃ φ ∈ A, x ∈ φ.source) ∧
      (∀ φ ∈ A, ∀ x ∈ φ.source, x ≫ p ∈ c.source) := by
  let Z := range (fun a : RationalPoint ℂ D => a ≫ i)
  let A : Set (OpenPartialHomeomorph (RationalPoint ℂ Y) (Vec m × Vec r)) :=
    {φ | IsRegularChart φ ∧
      (∀ x ∈ φ.source, x ≫ p ∈ c.source ∧ (φ x).1 = c.toCoord (x ≫ p)) ∧
      ((∀ x ∈ φ.source, x ∉ Z) ∨ ∀ x ∈ φ.source, (x ∈ Z ↔ (φ x).2 = 0))}
  refine ⟨A, ⟨fun φ hφ x hx => (hφ.2.1 x hx).2, ?_, fun φ hφ => hφ.2.2⟩,
    ?_, fun φ hφ x hx => (hφ.2.1 x hx).1⟩
  · intro φ hφ ψ hψ z hz
    exact ((hφ.1.contDiffAt_transition hψ.1 hz).restrict_scalars ℝ).contDiffWithinAt
  · intro x hx
    by_cases h : x ∈ Z
    · obtain ⟨a, rfl⟩ := h
      obtain ⟨φ, hφa, hφ, hcoord⟩ := exists_boundaryChart (r := r) p i c a hx
      exact ⟨φ, ⟨hφ, fun y hy => ⟨(hcoord y hy).1, (hcoord y hy).2.1⟩,
        Or.inr fun y hy => (hcoord y hy).2.2⟩, hφa⟩
    · obtain ⟨φ, hφx, hφ, hcoord⟩ := exists_submersionChart (r := r) p c x hx
      exact ⟨φ.restrOpen Zᶜ hZ.isOpen_compl,
        ⟨hφ.restrOpen _ _, fun y hy => hcoord y hy.1, Or.inl fun y hy => hy.2⟩,
        ⟨hφx, h⟩⟩

end Langlands.AlgebraicGeometry.PointManifold
