import Langlands.Endoscopy.Real.ProductRealRotationMirrorAction
import Langlands.Endoscopy.Classical.EvenOrthogonalComponentProof
import Langlands.BaseChange.TwistedCharacter.SemidirectTopology

/-! # Full real orthogonal group in the coordinates of the rotation model -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real

open EvenOrthogonal (full special)
open EllipticPlanes EllipticCohomology
variable {m : ℕ} {d : ℝˣ} {z : PairSigns m} {e : Chart d z}

theorem EllipticPlanes.ComplexChart.realizes_iff_realMirror (E : ComplexChart e)
    (δ : full m d) (u : CompactElliptic m) : E.Realizes δ u ↔ δ = e.rotate u * E.realMirror := by
  have hu := E.realizes_mul E.realizes_realMirror u
  rw [mul_one] at hu
  constructor
  · intro h
    exact (show ExtendsReal _ _ from h).unique hu
  · rintro rfl
    exact hu

open SemidirectProduct
namespace ProductGlobalization.Cartan
open TorusCocycle

open RealReductive RealReductive.RealReductiveGroup
open scoped RealReductive
variable {s : Shape} {hn : s.NO = 2 * (m + 1)}
namespace Frame.RotationModel

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  {F : Frame R 𝔥 P s} (M : F.RotationModel hc ht hn e) (E : ComplexChart e)

/-- Send the nontrivial component generator to the chart reflection. -/
def mirrorAssemble (M : F.RotationModel hc ht hn e) (E : ComplexChart e) :
    (G ⋊[M.mirrorAction E] ℤˣ) →* full m d :=
  SemidirectProduct.lift ((special m d).subtype.comp M.groupIso.toMonoidHom) E.mirrorComponent
    (fun a => MonoidHom.ext (M.mirrorAction_apply E a))

theorem mirrorAssemble_apply (x : G ⋊[M.mirrorAction E] ℤˣ) :
    M.mirrorAssemble E x = (M.groupIso x.left).val * E.mirrorComponent x.right := rfl

theorem det_mirrorAssemble (x : G ⋊[M.mirrorAction E] ℤˣ) :
    (EvenOrthogonal.det m d (M.mirrorAssemble E x)).val = ((x.right : ℤ) : ℝ) := by
  rw [mirrorAssemble_apply,map_mul,show EvenOrthogonal.det m d (M.groupIso x.left).val = 1 from
    (M.groupIso x.left).property,one_mul,E.det_mirrorComponent]

theorem mirrorAssemble_bijective : Function.Bijective (M.mirrorAssemble E) := by
  constructor
  · intro x y h
    have hr : x.right = y.right := by
      apply Units.ext
      apply Int.cast_injective (α := ℝ)
      rw [← M.det_mirrorAssemble E,← M.det_mirrorAssemble E,h]
    refine SemidirectProduct.ext (M.groupIso.injective (Subtype.ext ?_)) hr
    rw [mirrorAssemble_apply,mirrorAssemble_apply,hr] at h
    exact mul_right_cancel h
  · intro g
    obtain ⟨a,ha⟩ : ∃ a : ℤˣ, EvenOrthogonal.det m d g = EvenOrthogonal.det m d (E.mirrorComponent a) := by
      rcases EvenOrthogonal.det_eq_one_or_neg_one g with h|h
      · exact ⟨1,Units.ext (by rw [E.det_mirrorComponent,h]; simp)⟩
      · exact ⟨-1,Units.ext (by rw [E.det_mirrorComponent,h]; simp)⟩
    have hg : g * (E.mirrorComponent a)⁻¹ ∈ special m d := by
      rw [EvenOrthogonal.special,MonoidHom.mem_ker,map_mul,map_inv,ha,mul_inv_cancel]
    refine ⟨⟨M.groupIso.symm ⟨_,hg⟩,a⟩,?_⟩
    change (M.groupIso (M.groupIso.symm ⟨_,hg⟩)).val * E.mirrorComponent a = g
    rw [MulEquiv.apply_symm_apply]
    exact inv_mul_cancel_right _ _

/-- The abstract group isomorphism, without any continuity assumption on the model. -/
def mirrorEquiv (M : F.RotationModel hc ht hn e) (E : ComplexChart e) :
    (G ⋊[M.mirrorAction E] ℤˣ) ≃* full m d :=
  MulEquiv.ofBijective (M.mirrorAssemble E) (M.mirrorAssemble_bijective E)

theorem mirrorEquiv_apply (x : G ⋊[M.mirrorAction E] ℤˣ) :
    M.mirrorEquiv E x = (M.groupIso x.left).val * E.mirrorComponent x.right := rfl

theorem mirrorEquiv_inl (g : G) : M.mirrorEquiv E (inl g) = (M.groupIso g).val := by
  change (M.groupIso g).val * E.mirrorComponent 1 = _
  rw [map_one,mul_one]

theorem mirrorEquiv_realizes (t : R.cartanSubgroup 𝔥) :
    E.Realizes (M.mirrorEquiv E ⟨t.val.val,-1⟩) (F.toTorus hc ht t ∘ chamberOrder hn) := by
  rw [E.realizes_iff_realMirror]
  change (M.iso t.val).val * E.mirrorComponent (-1) = _
  rw [M.on_cartan,E.mirrorComponent_neg]
  rfl

theorem mirrorEquiv_continuous (hm : Continuous M.iso) : Continuous (M.mirrorEquiv E) := by
  have h₁ : Continuous M.groupIso := hm.comp (R.fullSliceEquiv (compact_zeroGroup hc ht)).symm.continuous
  have h₂ : Continuous E.mirrorComponent := continuous_of_discreteTopology
  exact (continuous_subtype_val.comp (h₁.comp (continuous_left _))).mul (h₂.comp (continuous_right _))

theorem mirrorEquiv_right_continuous :
    Continuous (fun g => ((M.mirrorEquiv E).symm g).right) := by
  let ι : ℤˣ → ℝ := fun a => ((a : ℤ) : ℝ)
  have he : Topology.IsClosedEmbedding ι :=
    (continuous_of_discreteTopology (f := ι)).isClosedEmbedding
      (fun _ _ h => Units.ext (Int.cast_injective (α := ℝ) h))
  apply he.isEmbedding.isInducing.continuous_iff.mpr
  have hc : Continuous (realFullGL m d) := continuous_induced_dom
  have hm : Continuous (EvenOrthogonal.matrix (m := m) (d := d)) := Units.continuous_val.comp hc
  apply hm.matrix_det.congr
  intro g
  rw [EvenOrthogonal.matrix_det]
  change _ = ((((M.mirrorEquiv E).symm g).right : ℤ) : ℝ)
  rw [← M.det_mirrorAssemble E]
  change _ = (EvenOrthogonal.det m d (M.mirrorEquiv E ((M.mirrorEquiv E).symm g))).val
  rw [MulEquiv.apply_symm_apply]

theorem mirrorEquiv_symm_continuous (hm' : Continuous M.iso.symm) :
    Continuous (M.mirrorEquiv E).symm := by
  have h₁ : Continuous M.groupIso.symm := (R.fullSliceEquiv (compact_zeroGroup hc ht)).continuous.comp hm'
  have h₂ : Continuous E.mirrorComponent := continuous_of_discreteTopology
  have hr := M.mirrorEquiv_right_continuous E
  have hl : Continuous (fun g => M.groupIso ((M.mirrorEquiv E).symm g).left) := by
    apply continuous_induced_rng.mpr
    apply (continuous_id.mul (h₂.comp hr).inv).congr
    intro g
    have h := (M.mirrorEquiv E).apply_symm_apply g
    rw [mirrorEquiv_apply] at h
    exact (eq_mul_inv_of_mul_eq h).symm
  apply (homeomorphProd _).isEmbedding.isInducing.continuous_iff.mpr
  exact ((h₁.comp hl).congr (fun g => M.groupIso.symm_apply_apply _)).prodMk hr

/-- The topological group isomorphism for a bicontinuous rotation model. -/
def mirrorHomeomorph (hm : Continuous M.iso) (hm' : Continuous M.iso.symm) :
    (G ⋊[M.mirrorAction E] ℤˣ) ≃ₜ* full m d :=
  { M.mirrorEquiv E with
    continuous_toFun := M.mirrorEquiv_continuous E hm
    continuous_invFun := M.mirrorEquiv_symm_continuous E hm' }

end Frame.RotationModel
end ProductGlobalization.Cartan
end Langlands.Endoscopy.Real
