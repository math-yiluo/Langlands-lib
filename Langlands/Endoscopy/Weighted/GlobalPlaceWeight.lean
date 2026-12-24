import Langlands.Endoscopy.Weighted.DecompositionRestriction
import Langlands.Endoscopy.Weighted.RestrictedSegment
import Langlands.Endoscopy.Weighted.InducedTransverseRoots

/-! # Global weighting of one unramified Lie family -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLieFamily
open Nonstandard RationalLie InvariantCut GMFamily Classical
open scoped ValuativeRel
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Δ : Type v} [Group Δ] [Finite Δ]
  {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M : Set D.I}
  {π : UnramifiedQuotient F Δ} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  (h : InvariantCut σ M) (f : Δ →* Γ) (d : ℕ) {C : LocalLevi π (σ.comp f) M}
  (U : LocalLieFamily C e) (hc : C.Integral) (hd : LeviDirections σ M) (he : InvariantFrame σ e)
  (b : RegularParameter π (σ.comp f) M) (χ : LeviClasses (U.y b) → ℂ)
  {Z : ToralPoint D (SeparableClosure F)} (hz : toralOrbit M Z = b.val)

/-- The same class integrals in global height units at a place of degree `d`. -/
def globalBlock : HeightBlock.{w,u,u} (inside e σ M) :=
  (h.decompositionRestriction e f).block d (U.localBlock b χ)

/-- A root Levi value in global units, with the coroot length evaluated in
its respective fixed space on each side. -/
def globalRootValue (i : D.I) : ℂ :=
  (d : ℂ) * (U.rootLeviValue hc b χ i / ‖C.invariantCut.corootPoint e i‖) * ‖h.corootPoint e i‖

include hc hz in
theorem globalBlock_of_unit (hu : ToralPoint.UnitOutside F Z M) :
    ∃ A : LeviBlock.{w,u,u} (h.fixedRow hd he ⊤), A.block = U.globalBlock h f d b χ ∧
      A.ConstantOfMass (U.localBlock b χ).mass := by
  let B := U.leviBlock hc (hd.along f) (he.along f) b χ
  have hb : B.ConstantOfMass (U.localBlock b χ).mass :=
    U.constantOfMass_of_unit hc (hd.along f) (he.along f) χ hz hu rfl
  exact (h.decompositionRestriction e f).exists_constant (T := h.fixedRow hd he ⊤)
    (U := C.invariantCut.fixedRow (hd.along f) (he.along f) ⊤)
    (B := B) (Nat.cast_nonneg d) hb

include hz in
theorem globalBlock_of_transverse {i : D.I} (ht : ToralPoint.Transverse F Z M i) :
    ∃ A : LeviBlock.{w,u,u} (h.fixedRow hd he ⊤), A.block = U.globalBlock h f d b χ ∧
      A.Segment (h.corootPoint e i) (U.localBlock b χ).mass (U.globalRootValue h f d hc b χ i) := by
  let B := U.leviBlock hc (hd.along f) (he.along f) b χ
  have hs := U.segment_of_transverse hc (hd.along f) (he.along f) b χ hz ht
  have hn := C.invariantCut.corootPoint_ne_zero (he.along f) ht.outside
  have hl := C.invariantCut.finrank_rootLevi (he.along f) ht.outside
  have hr := (C.invariantCut.corootPoint_mem_iff (he.along f) i _).mpr
    (C.invariantCut.mem_rootLevi i)
  obtain ⟨A, ha, hv⟩ := (h.decompositionRestriction e f).exists_segment
    (T := h.fixedRow hd he ⊤)
    (U := C.invariantCut.fixedRow (hd.along f) (he.along f) ⊤) (B := B) (x := (h.along f).corootHeight e i)
    (Nat.cast_nonneg d) hs hn hl hr
  erw [h.project_corootHeight e f i, Complex.ofReal_natCast] at hv
  exact ⟨A, ha, hv⟩

include hd he hz in
theorem globalFaceValue_of_transverse {i : D.I} (ht : ToralPoint.Transverse F Z M i)
    (N : h.Interval) {Q : Finset (ambient e σ)}
    (hq : Q ∈ faces (relativeRoots e σ Set.univ) (inside e σ M))
    (heq : faceSpace (relativeRoots e σ Set.univ) (inside e σ M) Q = inside e σ N.roots) :
    (U.globalBlock h f d b χ).faceValue (relativeRoots e σ Set.univ) (inside e σ N.roots) Q =
      (h.fixedSpaces e).transverseValue N (i ∈ N.roots) (U.localBlock b χ).mass
        (U.globalRootValue h f d hc b χ i) := by
  obtain ⟨A, ha, hs⟩ := U.globalBlock_of_transverse h f d hc hd he b χ hz ht
  have hv := A.value_of_segment hs N
  rw [h.corootPoint_mem_iff he] at hv
  rw [← ha]
  exact (A.descends N le_top Q hq heq).trans hv

include hc hd he hz in
theorem globalFaceValue_of_unit (hu : ToralPoint.UnitOutside F Z M)
    (N : h.Interval) {Q : Finset (ambient e σ)}
    (hq : Q ∈ faces (relativeRoots e σ Set.univ) (inside e σ M))
    (heq : faceSpace (relativeRoots e σ Set.univ) (inside e σ M) Q = inside e σ N.roots) :
    (U.globalBlock h f d b χ).faceValue (relativeRoots e σ Set.univ) (inside e σ N.roots) Q =
      if N = ⊥ then (U.localBlock b χ).mass else 0 := by
  obtain ⟨A, ha, hs⟩ := U.globalBlock_of_unit h f d hc hd he b χ hz hu
  have hv := A.value_of_constant hs.1 N
  rw [hs.2] at hv
  rw [← ha]
  exact (A.descends N le_top Q hq heq).trans hv

end Langlands.Endoscopy.Weighted.LocalLieFamily
