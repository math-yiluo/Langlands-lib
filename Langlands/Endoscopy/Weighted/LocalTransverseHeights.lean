import Langlands.Endoscopy.Weighted.TransverseDiscriminant
import Langlands.Endoscopy.Weighted.UnitFaceVanishing
import Langlands.Endoscopy.Weighted.RootLeviLine
import Langlands.Endoscopy.Weighted.LineHeights

/-! # Support of local heights at a transverse root -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLieFamily

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard RationalLie
open InvariantCut GMFamily Plancherel MeasureTheory Classical
open scoped ValuativeRel CategoryTheory.MonObj RationalLie RealInnerProductSpace

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) (h : C.Integral) (ν : cocharacterLattice C.P.torus)
    (hs : S ⊆ (C.direction ν).zeros) (hd : LeviDirections ρ S) (he : InvariantFrame ρ e)
    (b : RegularParameter π ρ S) (χ : LeviClasses (U.y b) → ℂ)
local notation "R" => relativeRoots e ρ Set.univ
local notation "A" => inside e ρ S

include hd he in
/-- On each contributing coset the whole central projection is fixed
simultaneously for all chambers. -/
theorem differencesIn_of_face_unit (hr : U.FaceUnitRatio h ν hs b) :
    (U.localBlock b χ).DifferencesIn R (A ⊓ (inside e ρ (C.direction ν).zeros)ᗮ) := by
  let W := fixedFlat e ρ (C.direction ν).zeros
  obtain ⟨X⟩ := (C.faceChart h ν).nonempty_coordinates hs hd
  intro c
  filter_upwards with t ht P Q
  refine ⟨(A).sub_mem (Submodule.coe_mem _) (Submodule.coe_mem _), ?_⟩
  intro v hv
  let u : W := ⟨v.val, hv⟩
  obtain ⟨z, hz, k, hk, hg⟩ := U.face_factor_of_unit h ν hs b hr c t.out
    (U.mem_lattice_of_localBlock_ne_zero b χ c t ht)
  have hi (a : Fin (C.parabolics.n + 1)) :
      ⟪u.val, (LeviHeight.lift C.P C.L ρ e U.height
        ((C.parabolics.chart a).height (z * k))).val⟫ = ⟪u, X.height e z⟫ := by
    obtain ⟨d, hd'⟩ := C.height_eq_refinement ν h hs a hz
    rw [LocalParabolic.height_mul_of_mem_integralPoints _ _ hk, hd',
      ← W.inner_orthogonalProjectionOnto_eq_of_mem_left u, X.project_height U he d.val d.property]
  rw [inner_sub_right, sub_eq_zero, Submodule.coe_neg, Submodule.coe_neg,
    inner_neg_right, inner_neg_right]
  apply congrArg Neg.neg
  change ⟪v, (U.chamberHeight (C.chamberEquiv e) t.out P.val).val⟫ =
    ⟪v, (U.chamberHeight (C.chamberEquiv e) t.out Q.val).val⟫
  rw [hg, U.chamberHeight_apply, U.chamberHeight_apply]
  exact (hi _).trans (hi _).symm

variable {Z : ToralPoint D (SeparableClosure F)} (hz : toralOrbit S Z = b.val)
    {i : D.I} (ht : ToralPoint.Transverse F Z S i)

include hz in
theorem unitRatio_of_unit_roots
    (hu : ∀ j ∉ S, LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
      (Z (D.datum.root j)) = 0) : U.UnitRatio h b := by
  intro c
  exact le_of_eq (U.face_ratio_of_unit_roots h _ (C.chart_zeros 0).ge b hz
    (by rw [C.chart_zeros]; exact hu) c)

include h hd he hz ht in
theorem differencesIn_of_transverse :
    (U.localBlock b χ).DifferencesIn R
      ((C.invariantCut.fixedSpaces e).relative (C.invariantCut.rootLevi i)) := by
  let N := C.invariantCut.rootLevi i
  obtain ⟨τ, hτ⟩ := C.exists_face_direction N
  have hsub := N.contains.trans hτ.ge
  have hi : i ∈ (C.direction τ).zeros := hτ.ge (C.invariantCut.mem_rootLevi i)
  have hm := U.differencesIn_of_face_unit h τ hsub hd he b χ
    (U.faceUnitRatio_of_transverse h τ hsub b hz ht hi)
  rw [hτ] at hm
  exact hm

/-- The weighted integral in the smallest Levi containing the given root. -/
def rootLeviValue (i : D.I) : ℂ :=
  U.localLeviValue h b χ (C.invariantCut.rootLevi i)

include hz ht in
/-- The full family of heights on support gives a segment in the
projected coroot direction. The first moment times its length is
the value on the smallest Levi containing the pair. -/
theorem segment_of_transverse :
    (U.leviBlock h hd he b χ).Segment (C.invariantCut.corootPoint e i)
      (U.localBlock b χ).mass (U.rootLeviValue h b χ i) :=
  (U.leviBlock h hd he b χ).segment_of_line
    (C.invariantCut.corootPoint_ne_zero he ht.outside)
    ((C.invariantCut.corootPoint_mem_iff he i _).mpr (C.invariantCut.mem_rootLevi i))
    (C.invariantCut.finrank_rootLevi he ht.outside)
    (U.differencesIn_of_transverse h hd he b χ hz ht)

include hd he hz ht in
theorem localLeviValue_of_transverse (N : C.invariantCut.Interval) :
    U.localLeviValue h b χ N =
      (C.invariantCut.fixedSpaces e).transverseValue N (i ∈ N.roots)
        (U.localBlock b χ).mass (U.rootLeviValue h b χ i) := by
  have hv := (U.leviBlock h hd he b χ).value_of_segment
    (U.segment_of_transverse h hd he b χ hz ht) N
  rw [C.invariantCut.corootPoint_mem_iff he] at hv
  exact hv

include h hd he hz ht in
theorem value_zero_of_transverse
    (hr : 1 < Module.finrank ℝ ((C.invariantCut.fixedSpaces e).relative ⊤)) :
    U.family.value b χ = 0 := by
  rw [← U.leviBlock_value_top h hd he, LeviBlock.value_of_segment
    _ (U.segment_of_transverse h hd he b χ hz ht), LeviSpaces.transverseValue]
  have hn : (⊤ : C.invariantCut.Interval) ≠ ⊥ := by
    intro htop
    rw [htop, LeviSpaces.relative_bot, finrank_bot] at hr
    omega
  rw [ite_eq_right hn, ite_eq_right (fun h => hr.ne' h.1)]

end Langlands.Endoscopy.Weighted.LocalLieFamily
