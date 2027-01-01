import Langlands.Stabilization.Geometric.LocalCentralEpsilon
import Langlands.Endoscopy.GeometricTransfer.CentralTranslation
import Langlands.Stabilization.Ordinary.Spectral.CentralValuationFibres
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryAction
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.Representation.Plancherel.RationalCentralQuotient
import Langlands.Representation.Plancherel.RationalUnramifiedRestriction
import Langlands.Representation.Plancherel.SplitComponentLatticeBridge

/-! # The two valuation heights of an auxiliary extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.AuxiliaryHeight

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Local Ordinary.Spectral Plancherel Additive
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (Y : StableSpace F)
  {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- A projected height fibre can contain several full heights modulo the
periods of the auxiliary kernel. -/
structure FiniteComparison (D : HeightChart (rationalPoints Y.J) A)
    (d : HeightChart (rationalPoints Y.J) B) : Prop where
  descends : ∀ x y, D.height x = D.height y → d.height x = d.height y
  cover : ∀ b : B, ∃ s : Set A, s.Finite ∧ ∀ x, d.height x = b →
    ∃ c, D.height (Y.E.includeCenter c * x) ∈ s
  compact : ∀ a : A, IsCompact ((Y.E.project.ker : Set (rationalPoints Y.J)) ∩
    (fun x => D.linear (Additive.ofMul x)) ⁻¹' {a})

abbrev fullValuation := ordinaryChart Y.E.upstairs.isConnectedReductive

abbrev baseValuation := ordinaryChart Y.E.downstairs.isConnectedReductive

/-- Pull the valuation of the endoscopic group back to the extension. -/
def projectedValuation : HeightChart (rationalPoints Y.J) (valuationLattice Y.H) where
  linear := (baseValuation Y).linear.comp Y.E.project.toAdditive
  origin := 0
  loc := (baseValuation Y).loc.comp_continuous Y.E.continuous_project

theorem compact_valuation_fibre {Z : Subgroup (rationalPoints Y.H)}
    (hc : IsClosed (Z : Set (rationalPoints Y.H)))
    (hZ : Z.comap Y.E.project ≤ centralPoints Y.J) (a : valuationLattice Y.J) :
    IsCompact (((Z.comap Y.E.project) : Set (rationalPoints Y.J)) ∩
      (fun x => (fullValuation Y).linear (Additive.ofMul x)) ⁻¹' {a}) := by
  have ht : IsClosed (Z.comap Y.E.project : Set (rationalPoints Y.J)) :=
    hc.preimage Y.E.continuous_project
  have hz : Z.comap Y.E.project ≤ Subgroup.center (rationalPoints Y.J) := fun _ h =>
    Subgroup.mem_center_iff.mpr fun x =>
      (SimultaneousTransfer.commute_of_mem_center (hZ h) x).eq.symm
  exact compact_central_valuation_fibre Y.E.upstairs.isConnectedReductive ht hz a

theorem compact_valuation_kernel (a : valuationLattice Y.J) :
    IsCompact ((Y.E.project.ker : Set (rationalPoints Y.J)) ∩
      (fun x => (fullValuation Y).linear (Additive.ofMul x)) ⁻¹' {a}) := by
  have ht : IsClosed (Y.E.project.ker : Set (rationalPoints Y.J)) :=
    isClosed_singleton.preimage Y.E.continuous_project
  have hz : Y.E.project.ker ≤ Subgroup.center (rationalPoints Y.J) := by
    rw [Y.S.action.kernel]
    exact Y.E.central.range_le_center
  exact compact_central_valuation_fibre Y.E.upstairs.isConnectedReductive ht hz a

private theorem upper_zero {x : rationalPoints Y.J} (hx : x ∈ rationalCommonNormKernel Y.J) :
    (fullValuation Y).linear (Additive.ofMul x) = 0 := by
  change x ∈ (rationalCommonNormKernel Y.J : Set _) at hx
  rw [← ordinaryChart_kernel Y.E.upstairs.isConnectedReductive] at hx
  exact hx

private theorem lower_zero {x : rationalPoints Y.J} (hx : x ∈ rationalCommonNormKernel Y.J) :
    (projectedValuation Y).linear (Additive.ofMul x) = 0 := by
  have hp : Y.E.project x ∈ rationalCommonNormKernel Y.H :=
    rationalCommonNormKernel_le_comap Y.E.π hx
  change Y.E.project x ∈ (rationalCommonNormKernel Y.H : Set _) at hp
  rw [← ordinaryChart_kernel Y.E.downstairs.isConnectedReductive] at hp
  exact hp

theorem valuation_descends (x y : rationalPoints Y.J)
    (h : (fullValuation Y).height x = (fullValuation Y).height y) :
    (projectedValuation Y).height x = (projectedValuation Y).height y := by
  have hxy : x / y ∈ rationalCommonNormKernel Y.J := by
    change x / y ∈ (rationalCommonNormKernel Y.J : Set _)
    rw [← ordinaryChart_kernel Y.E.upstairs.isConnectedReductive]
    change (fullValuation Y).linear (Additive.ofMul (x / y)) = 0
    rw [ofMul_div, map_sub, sub_eq_zero]
    exact add_left_cancel h
  have he := lower_zero Y hxy
  rw [ofMul_div, map_sub, sub_eq_zero] at he
  exact congrArg ((projectedValuation Y).origin + ·) he

/-- Finitely many translates of the product of the norm kernel and the
centre suffice to cover the rational points. -/
theorem finite_central_cover :
    ∃ R : Set (rationalPoints Y.J), R.Finite ∧ ∀ x, ∃ r ∈ R,
      ∃ k ∈ rationalCommonNormKernel Y.J, ∃ z ∈ Subgroup.center (rationalPoints Y.J),
        r * (k * z) = x := by
  classical
  obtain ⟨T, s, hs⟩ := exists_isSplitComponent Y.J
  have hc := hs.isCentralSplitTorus.isCentral
  have hi := characterRestrict_injective_of_centralSplitTorusCharacter
    centralSplitTorusCharacter Y.E.upstairs.isConnectedReductive hs
  have hind := RenardCartan.finiteIndex_splitValuationImage_of_injective
    Y.E.upstairs.isConnectedReductive s hs hi
  let U := rationalCommonNormKernel Y.J ⊔ (rationalPoints.map s).range
  let : Finite (rationalPoints Y.J ⧸ U) := finite_rationalCentralQuotient s hc hind
  let f : rationalPoints Y.J ⧸ U → rationalPoints Y.J := Quotient.out
  refine ⟨Set.range f, Set.finite_range f, fun x => ?_⟩
  let r := f (QuotientGroup.mk x)
  have he : r⁻¹ * x ∈ U := QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk x))
  obtain ⟨k, hk, z, hz, e⟩ := Subgroup.mem_sup_of_normal_left.mp he
  exact ⟨r, ⟨_, rfl⟩, k, hk, z, hc.range_le_center hz, by rw [e, mul_inv_cancel_left]⟩

theorem compact_lifts {K : Set (rationalPoints Y.H)} (hK : IsCompact K) :
    ∃ S : Set (rationalPoints Y.J), IsCompact S ∧ K ⊆ Y.E.project '' S := by
  classical
  choose L hL hmem using fun p : rationalPoints Y.J => exists_compact_mem_nhds p
  let U := fun p => Y.E.project '' interior (L p)
  have hU : ∀ p, IsOpen (U p) := fun p => Y.S.action.openMap _ isOpen_interior
  obtain ⟨s, h⟩ := hK.elim_finite_subcover U hU fun y _ => by
    obtain ⟨p, rfl⟩ := Y.S.action.surjective y
    exact mem_iUnion.mpr ⟨p, p, mem_interior_iff_mem_nhds.mpr (hmem p), rfl⟩
  refine ⟨⋃ p ∈ (s : Set (rationalPoints Y.J)), L p,
    s.finite_toSet.isCompact_biUnion (fun p _ => hL p), fun y hy => ?_⟩
  obtain ⟨p, hp, q, hq, he⟩ := mem_iUnion₂.mp (h hy)
  exact ⟨q, mem_iUnion₂.mpr ⟨p, hp, interior_subset hq⟩, he⟩

private theorem closed_centre (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] : IsClosed (Subgroup.center G : Set G) := by
  have he : (Subgroup.center G : Set G) = ⋂ x : G, {z : G | x * z = z * x} := by
    ext z
    simp only [SetLike.mem_coe, Subgroup.mem_center_iff, mem_iInter, mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

private theorem cover_one (r : rationalPoints Y.J) (b : valuationLattice Y.H) :
    ∃ s : Set (valuationLattice Y.J), s.Finite ∧
      ∀ k ∈ rationalCommonNormKernel Y.J, ∀ z ∈ Subgroup.center (rationalPoints Y.J),
        (projectedValuation Y).height (r * (k * z)) = b →
        ∃ c, (fullValuation Y).height (Y.E.includeCenter c * (r * (k * z))) ∈ s := by
  have hc := compact_central_valuation_fibre Y.E.downstairs.isConnectedReductive
    (closed_centre (rationalPoints Y.H)) le_rfl (b - (projectedValuation Y).linear (ofMul r))
  obtain ⟨K, hK, hsub⟩ := compact_lifts Y hc
  refine ⟨_, finite_height_image (fullValuation Y)
    (hK.image (continuous_const.mul continuous_id :
      Continuous (fun y : rationalPoints Y.J => r * y))), ?_⟩
  intro k hk z hz hb
  have hz' : Y.E.project z ∈ Subgroup.center (rationalPoints Y.H) :=
    Subgroup.map_center_le_center Y.S.action.surjective ⟨z, hz, rfl⟩
  have he : (baseValuation Y).linear (ofMul (Y.E.project z)) =
      b - (projectedValuation Y).linear (ofMul r) := by
    rw [height_mul_left, height_mul_left, lower_zero Y hk, add_zero] at hb
    rw [← hb, add_sub_cancel_right]
    change _ = 0 + (baseValuation Y).linear (ofMul (Y.E.project z))
    rw [zero_add]
  obtain ⟨y, hy, hpy⟩ := hsub (show Y.E.project z ∈ _ from ⟨hz', he⟩)
  have hd : y / z ∈ Y.E.project.ker := by rw [MonoidHom.mem_ker, map_div, hpy, div_self']
  rw [Y.S.action.kernel] at hd
  obtain ⟨c, ec⟩ := hd
  refine ⟨c, r * y, ⟨y, hy, rfl⟩, ?_⟩
  rw [ec, height_mul_left, height_mul_left, height_mul_left, height_mul_left, upper_zero Y hk,
    add_zero, ofMul_div, map_sub]
  unfold HeightChart.height
  abel

theorem valuation_comparison :
    FiniteComparison Y (fullValuation Y) (projectedValuation Y) where
  descends := valuation_descends Y
  cover := by
    intro b
    obtain ⟨R, hR, h⟩ := finite_central_cover Y
    choose s hs hc using fun r => cover_one Y r b
    refine ⟨⋃ r ∈ R, s r, hR.biUnion (fun r _ => hs r), fun x hx => ?_⟩
    obtain ⟨r, hr, k, hk, z, hz, rfl⟩ := h x
    obtain ⟨c, hmem⟩ := hc r k hk z hz hx
    exact ⟨c, mem_iUnion₂.mpr ⟨r, hr, hmem⟩⟩
  compact := compact_valuation_kernel Y

end Langlands.Stabilization.Geometric.AuxiliaryHeight
