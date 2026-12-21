import Langlands.TraceFormula.Ordinary.Extension
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Continuity of central projections on the adelic height domain -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology
open AlgebraicGeometry CategoryTheory
open scoped CompactlySupported Pointwise CategoryTheory.MonObj
open Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral

section

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {Z : Subgroup H}

/-- Continuity of the character integral on a closed subgroup, with
compact support in the integration variable locally in the parameter. -/
theorem continuous_centralLift_project (hZ : IsClosed (Z : Set H))
    (dz : Measure Z) [IsFiniteMeasureOnCompacts dz] (χ : Z →* Circle)
    (hc : Continuous χ) (f : C_c(H, ℂ)) :
    Continuous (CentralLift.project dz χ f) := by
  let a (x : H) (z : Z) := f (z.val * x) * (χ z : ℂ)
  have ha : Continuous (Function.uncurry a) :=
    (f.continuous.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)).mul
      (continuous_subtype_val.comp (hc.comp continuous_snd))
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  let S := (Subtype.val : Z → H) ⁻¹' (tsupport f * K⁻¹)
  have hS : IsCompact S :=
    hZ.isClosedEmbedding_subtypeVal.isCompact_preimage (f.hasCompactSupport.mul hK.inv)
  let : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have h := continuous_parametric_integral_of_continuous («μ» := dz) ha hS
  apply h.continuousAt.congr_of_eventuallyEq
  filter_upwards [hx] with y hy
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  change f (z.val * y) * (χ z : ℂ) = 0
  have he : f (z.val * y) = 0 := by
    by_contra hn
    exact hz ⟨z.val * y, subset_tsupport f hn, y⁻¹, Set.inv_mem_inv.mpr hy,
      mul_inv_cancel_right _ _⟩
  rw [he, zero_mul]

end

open Langlands.Global Langlands.Global.AdelicGroupPoints CentralFibre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (Z : Subgroup (AdelicGroupPoints F G))

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G

/-- Factorization of the height domain by the centre and the norm-one group. -/
def centralProduct (hZ : Z ≤ Subgroup.center A) : Z × H →* domain Z where
  toFun p := ofCentral Z p.1 * ofNormOne Z p.2
  map_one' := by simp
  map_mul' p q := by
    apply Subtype.ext
    change (p.1.val * q.1.val) * (p.2.val * q.2.val) =
      (p.1.val * p.2.val) * (q.1.val * q.2.val)
    have h := Subgroup.mem_center_iff.mp (hZ q.1.property) p.2.val
    rw [mul_assoc, ← mul_assoc q.1.val, ← h, mul_assoc, mul_assoc]

theorem isQuotientMap_centralProduct (hZ : Z ≤ Subgroup.center A)
    (hc : IsClosed (Z : Set A)) (hd : IsClosed (domain Z : Set A)) :
    IsQuotientMap (centralProduct Z hZ) := by
  let : LocallyCompactSpace (domain Z) := hd.locallyCompactSpace
  let : SigmaCompactSpace Z := hc.sigmaCompactSpace
  have hs : Function.Surjective (centralProduct Z hZ) := by
    intro x
    obtain ⟨z, hz⟩ := (mem_domain Z _).mp x.property
    exact ⟨(z⁻¹, ⟨_, hz⟩), Subtype.ext (inv_mul_cancel_left z.val x.val)⟩
  have ht : Continuous (centralProduct Z hZ) :=
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  exact ((centralProduct Z hZ).isOpenMap_of_sigmaCompact hs ht).isQuotientMap ht hs

/-- Projected norm-one tests are continuous on a closed adelic height domain. -/
theorem continuous_height_project (hZ : Z ≤ Subgroup.center A)
    (hc : IsClosed (Z : Set A)) (hd : IsClosed (domain Z : Set A))
    (dz : Measure (kernel Z)) [IsFiniteMeasureOnCompacts dz] [Measure.IsMulRightInvariant dz]
    (ζ : Z →* Circle) (hζ : Continuous ζ) (f : C_c(H, ℂ)) :
    Continuous (project Z dz ζ f) := by
  apply (isQuotientMap_centralProduct Z hZ hc hd).continuous_iff.mpr
  have hi : Continuous (inclusion Z) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hp := continuous_centralLift_project (Z := kernel Z) (hc.preimage continuous_subtype_val)
    dz (ζ.comp (inclusion Z)) (hζ.comp hi) f
  have he : project Z dz ζ f ∘ centralProduct Z hZ = fun p : Z × H =>
      (ζ p.1 : ℂ)⁻¹ * CentralLift.project dz (ζ.comp (inclusion Z)) f p.2 := by
    funext p
    exact (project_mul Z dz ζ f p.1 (ofNormOne Z p.2)).trans
      (congrArg ((ζ p.1 : ℂ)⁻¹ * ·) (project_normOne Z dz ζ f p.2))
  rw [he]
  exact ((continuous_subtype_val.comp (hζ.comp continuous_fst)).inv₀
    (fun p => Circle.coe_ne_zero _)).mul (hp.comp continuous_snd)

theorem height_project_mem (hZ : Z ≤ Subgroup.center A)
    (hc : IsClosed (Z : Set A)) (hd : IsClosed (domain Z : Set A))
    (dz : Measure (kernel Z)) [IsFiniteMeasureOnCompacts dz] [Measure.IsMulRightInvariant dz]
    (ζ : Z →* Circle) (hζ : Continuous ζ) (f : C_c(H, ℂ)) :
    project Z dz ζ f ∈ continuousTestSubmodule (Z.subgroupOf (domain Z))
      (restrictCharacter (center_le_domain Z) ζ) := by
  refine ⟨continuous_height_project Z hZ hc hd dz ζ hζ f, ?_, ?_⟩
  · intro z x
    exact project_mul Z dz ζ f ⟨z.val.val, z.property⟩ x
  · obtain ⟨C, hC, h⟩ := compact_mod Z dz ζ f
    refine ⟨C, hC, closure_minimal ?_
      (IsClosed.mul_right_of_isCompact (hc.preimage continuous_subtype_val) hC)⟩
    intro x hx
    obtain ⟨z, hz⟩ := h x hx
    exact ⟨(ofCentral Z z)⁻¹, Z.inv_mem z.property, _, hz, inv_mul_cancel_left _ _⟩

end Langlands.Stabilization.Ordinary.Spectral
