import Langlands.Stabilization.Local.WeightedReal.KRealFull
import Langlands.Stabilization.Local.WeightedReal.KRealExtensionProof
import Langlands.Stabilization.Local.WeightedReal.RealFullRegularProof

/-! # Determination and normalization of the full-Levi K-space integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open SimultaneousTransfer Transfer.Archimedean GeometricTransfer KOrbital
open scoped CategoryTheory.MonObj TensorProduct Manifold ContDiff
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Local.WeightedReal

variable {K : MW.KSpace} (C : KOrbital.Data K)

private lemma self_conjugate (x : K.points) : K.Conjugate x x := by
  obtain ⟨i, x⟩ := x
  have h (y : Geometric.barSpec ℝ ⟶ (K.family.component i).G.X) :
      (K.frame.ψ i i).toFun (𝟙 _) y = y :=
    ((K.frame.ψ i i).toFun (𝟙 _)).injective (K.frame.comp i i i (𝟙 _) y).symm
  have he := K.maps.compose i i i
  rw [h] at he
  have hs : K.maps.shift i i = 1 :=
    mul_right_cancel (he.symm.trans (one_mul _).symm)
  refine ⟨1, ?_⟩
  let y := (K.family.component i).G.constantPoint x (Geometric.barSpec ℝ)
  change (K.frame.ψ i i).toFun (𝟙 _) y * (𝟙 _ ≫ K.maps.shift i i) =
    1 * y * (1 ≫ (K.θ i).hom.hom.hom)⁻¹
  rw [h, Category.id_comp, hs, MonObj.one_comp, inv_one, one_mul]

private lemma all_regular_cover : kRegularCover C (kFullClasses K) Set.univ := by
  constructor
  · rintro ⟨i, p⟩ _
    have hp := p.property.some.semisimple
    let s : {x : K.points // K.Semisimple x} := ⟨⟨i, p.val⟩, hp⟩
    refine ⟨s, rfl, p.val, ⟨hp, self_conjugate s.val⟩, hp, 1, Subgroup.one_mem _, ?_, one_mul _⟩
    intro n ρ
    rw [map_one]
    change IsNilpotent ((1 : Matrix (Fin n) (Fin n) ℝ) - 1)
    rw [sub_self]
    exact ⟨1, pow_one _⟩
  · intro j v hv
    rw [show v = 0 from funext fun p => hv p (Set.mem_univ p)]
    exact Submodule.zero_mem _

private lemma full_represents (f : KOrbital.I C ⊗[ℂ] Mes C) :
    kRepresents C (kFullClasses K) (kRegularValues C f) ((kFullInvariant C).flip f) := by
  intro j
  refine ⟨f, by rw [sub_self]; exact Submodule.zero_mem _, ?_⟩
  intro d
  induction d using TensorProduct.inductionOn with
  | tmul δ m => rfl
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, LinearMap.add_apply]

private lemma full_regular_value (f : KOrbital.I C ⊗[ℂ] Mes C) (p : Σ i, Regular (K.θ i))
    (d : kFullGeom C) (he : d.val.toLinearMap = (invariant C).tests.eval p) :
    (kFullInvariant C).flip f (d ⊗ₜ[ℂ] (coord C).toLinearMap) = kRegularValues C f p := by
  let y := testCoord C (KOrbital.I C) f
  change (coord C (vector C) • d.val) y = (invariant C).tests.eval p y
  rw [← he, vector, LinearEquiv.apply_symm_apply, one_smul]
  rfl

private lemma full_regular_span (hs : kRegularSpan C Set.univ ≤ kFullGeom C)
    (F G : Module.Dual ℂ (kFullGeom C ⊗[ℂ] DualMes C))
    (h : ∀ (p : Σ i, Regular (K.θ i)) (d : kFullGeom C),
      d.val.toLinearMap = (invariant C).tests.eval p →
      F (d ⊗ₜ[ℂ] (coord C).toLinearMap) = G (d ⊗ₜ[ℂ] (coord C).toLinearMap))
    (d : kFullGeom C) (hd : d.val ∈ kRegularSpan C Set.univ) (m : DualMes C) :
    F (d ⊗ₜ[ℂ] m) = G (d ⊗ₜ[ℂ] m) := by
  have aux (x : KOrbital.I C →L[ℂ] ℂ) (hx : x ∈ kRegularSpan C Set.univ) :
      F ((⟨x, hs hx⟩ : kFullGeom C) ⊗ₜ[ℂ] m) = G ((⟨x, hs hx⟩ : kFullGeom C) ⊗ₜ[ℂ] m) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, _, hp⟩ := hx
      have hm : dualCoord C m • (coord C).toLinearMap = m := (dualCoord C).symm_apply_apply m
      rw [← hm, TensorProduct.tmul_smul, map_smul, map_smul, h p _ hp]
    | zero =>
      change F ((0 : kFullGeom C) ⊗ₜ[ℂ] m) = G ((0 : kFullGeom C) ⊗ₜ[ℂ] m)
      simp
    | add a b ha hb h₁ h₂ =>
      let u : kFullGeom C := ⟨a, hs ha⟩
      let z : kFullGeom C := ⟨b, hs hb⟩
      change F ((u + z) ⊗ₜ[ℂ] m) = G ((u + z) ⊗ₜ[ℂ] m)
      rw [TensorProduct.add_tmul, map_add, map_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | smul a b hb h' =>
      let z : kFullGeom C := ⟨b, hs hb⟩
      change F ((a • z) ⊗ₜ[ℂ] m) = G ((a • z) ⊗ₜ[ℂ] m)
      rw [← TensorProduct.smul_tmul', map_smul, map_smul]
      exact congrArg (a • ·) h'
  exact aux d.val hd

theorem kRealFull : KRealFullStatement := by
  intro K C
  have hc := all_regular_cover C
  obtain ⟨hs, hu⟩ := (kRealExtension _ K C (kFullClasses K)).1 Set.univ hc
  refine ⟨hc, hs, ?_, ?_⟩
  · intro f
    have hf := full_represents C f
    refine ⟨hf, ?_⟩
    intro v F hF
    constructor
    · rintro rfl
      exact full_regular_value C f
    · intro h
      apply hu _ _ _ _ hF hf
      exact full_regular_span C hs _ _ fun p d he =>
        (h p d he).trans (full_regular_value C f p d he).symm
  · intro i p D N
    let _ := (C i).affine
    let _ := (C i).affineHom
    let _ := (C i).finiteType
    let _ := (C i).norm
    let _ := (C i).normedSpace
    let _ := (C i).charts
    let _ := (C i).lie
    obtain ⟨δ, he, -⟩ := ((kRealRegular K C).1 i p).1
    have hδ : δ ∈ kRegularSpan C Set.univ :=
      Submodule.subset_span ⟨⟨i, p⟩, Set.mem_univ _, he⟩
    let d : kFullGeom C := ⟨δ, hs hδ⟩
    refine ⟨d, he, ?_⟩
    intro E _ _ _ _ _ R X
    obtain ⟨h, dh, hdh, hm, ht⟩ := realFullRegular _ _ D N p E R X
    refine ⟨h, dh, hdh, hm, ?_⟩
    intro m f n z
    obtain ⟨_, _, hw, ha⟩ := ht (C i).V (C i).h (f i)
    have hz : z = m n * ArchIntegrals.source D N (C i).V (C i).h p (f i) := by
      unfold z kFullInvariant
      rw [pairing_tmul]
      change m n * δ.toLinearMap ((invariant C).proj f) = _
      rw [he]
      rfl
    exact ⟨hz.trans (congrArg (m n * ·) hw.symm), hz.trans (congrArg (m n * ·) ha.symm)⟩

end Langlands.Stabilization.Local.WeightedReal
