import Langlands.Endoscopy.Weighted.UnitLocalHeights
import Langlands.Endoscopy.Weighted.WeightProjectionProof
import Langlands.Endoscopy.Weighted.LocalFaceProjection

/-! # Vanishing for a unit discriminant outside a proper face Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard RationalLie
open InvariantCut GMFamily Plancherel MeasureTheory Classical
open scoped ValuativeRel CategoryTheory.MonObj Pointwise RationalLie RealInnerProductSpace

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

section Volume
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- When a nonzero linear coordinate in the projection space is constant
on all the vertices, their projected convex hull is null. -/
theorem projectedWeight_zero_of_inner {I : Type*} [Finite I] [Nonempty I]
    {W : Submodule ℝ E} (Y : I → E) (v : W) (hv : v ≠ 0)
    (h : ∀ i j, ⟪v.val, Y i⟫ = ⟪v.val, Y j⟫) : projectedWeight W Y = 0 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let f := (innerSL ℝ v).toLinearMap
  let Z := fun i => W.orthogonalProjectionOnto (Y i)
  let j : I := Classical.arbitrary I
  have hk : LinearMap.ker f ≠ ⊤ := by
    intro e
    have hv' : v ∈ LinearMap.ker f := e ▸ Submodule.mem_top
    exact hv (inner_self_eq_zero.mp (show ⟪v, v⟫ = 0 from hv'))
  have hc : Convex ℝ {x : W | f x = f (Z j)} := by
    intro x hx y hy a b _ _ hab
    change f x = _ at hx
    change f y = _ at hy
    change f _ = _
    rw [map_add, map_smul, map_smul, hx, hy, ← add_smul, hab, one_smul]
  have hz : Set.range Z ⊆ {x : W | f x = f (Z j)} := by
    rintro _ ⟨i, rfl⟩
    change ⟪v, W.orthogonalProjectionOnto (Y i)⟫ = ⟪v, W.orthogonalProjectionOnto (Y j)⟫
    simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using h i j
  have hn : volume (convexHull ℝ (Set.range Z)) = 0 := by
    refine measure_mono_null ?_ (WeightProjection.volume_sub_mem_eq_zero _ hk (Z j))
    intro x hx
    change f (x - Z j) = 0
    rw [map_sub, sub_eq_zero]
    exact convexHull_min hz hc hx
  exact congrArg ENNReal.toReal hn

/-- All heights have a common coordinate in the relative space on the
support of each class density. The common value may vary with the point. -/
def HeightBlock.FixedCoordinate {a : Submodule ℝ E} (B : HeightBlock.{u,v,w} a)
    (R : Finset E) (v : relativeSpace R a) : Prop :=
  ∀ c, ∀ᵐ t ∂B.ν c, B.f c t ≠ 0 → ∀ P Q : parabolics R a,
    ⟪v.val, (B.H c t P.val).val⟫ = ⟪v.val, (B.H c t Q.val).val⟫

theorem HeightBlock.value_zero_of_fixedCoordinate {a : Submodule ℝ E}
    (B : HeightBlock.{u,v,w} a) {R : Finset E} [Nonempty (parabolics R a)]
    {v : relativeSpace R a} (hv : v ≠ 0) (h : B.FixedCoordinate R v) : B.value R = 0 := by
  refine Finset.sum_eq_zero fun c _ => integral_eq_zero_of_ae ?_
  filter_upwards [h c] with t ht
  by_cases hf : B.f c t = 0
  · simp [hf]
  have hh : HeightBlock.hull R (B.H c t) = 0 := by
    refine projectedWeight_zero_of_inner _ v hv fun P Q => ?_
    simp only [Submodule.coe_neg, inner_neg_right, ht hf P Q]
  simp [hh]

end Volume

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : LocalLevi π ρ S) {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace LocalLevi
variable (ν : cocharacterLattice C.P.torus) (h : C.Integral) (hs : S ⊆ (C.direction ν).zeros)

include h hs in
/-- Iwasawa decomposition inside the face Levi, using the restriction
of an arbitrary chamber of the ambient group. -/
theorem chart_factor_mem_face (a : Fin (C.parabolics.n + 1))
    {g : rationalPoints C.G} (hg : g ∈ C.faceGroup ν) :
    ∃ m : rationalPoints C.M, ∃ n ∈ C.faceGroup ν, n ∈ C.radical (C.chartVector a) ∧
      ∃ k ∈ C.B.integralPoints, g = rationalPoints.map C.i m * n * k := by
  let τ := C.torusMap (C.chartVector a)
  have hτ : SubgroupFunctor.range τ ≤ Dynamic.centralizer (C.torusMap ν) :=
    Dynamic.range_comp_le_centralizer_comp (C := C.P.torus) (C.P.inclusion ≫ C.i) _ _
  obtain ⟨ψ, -, hz, -, -, hp⟩ := Dynamic.exists_commuting_refinement _ _ hτ
  have ha := (C.centralizer_iff _).mpr (C.chart_zeros a)
  have hc : (Dynamic.centralizer ψ).IsRepresentedBy C.i := by
    refine ⟨ha.1, ?_⟩
    rw [hz]
    apply SubgroupFunctor.ext
    intro T
    change _ = _ ⊓ (Dynamic.centralizer (C.torusMap (C.chartVector a))).carrier T
    rw [← ha.2, inf_eq_right.mpr (FaceChart.levi_le hs T)]
  let N := fixedLeviParabolicModel C.redG ψ hc
  obtain ⟨b, hb⟩ := C.parabolics.complete N.P N.p N.l N.parabolic N.levi N.comp
  obtain ⟨p, hpb, k, hk, he⟩ := Set.eq_univ_iff_forall.mp (C.parabolics.chart b).covering g
  change p ∈ (SubgroupFunctor.range (C.parabolics.chart b).p).rationalPoints at hpb
  rw [hb, N.parabolic_rep.2] at hpb
  change p ∈ (↑((Dynamic.parabolic ψ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))) :
    Set (rationalPoints C.G)) at hpb
  rw [hp] at hpb
  obtain ⟨l, ⟨hl, hlp⟩, t, ht, rfl⟩ := hpb
  have hi : g⁻¹ * l ∈ C.B.integralPoints := by
    apply C.faceGroup_integral ν h ((C.faceGroup ν).mul_mem ((C.faceGroup ν).inv_mem hg) hl) ht
    rw [mul_assoc, ← he, mul_inv_rev, inv_mul_cancel_right]
    exact C.B.integralPoints.inv_mem hk
  obtain ⟨z, hz, n, hn, hzn⟩ := Dynamic.exists_centralizer_mul_unipotent τ hlp
  have hm : z ∈ (rationalPoints.map C.i).range := by
    change z ∈ (SubgroupFunctor.range C.i).rationalPoints
    rw [ha.2]
    exact hz
  obtain ⟨m, rfl⟩ := hm
  have hm' : rationalPoints.map C.i m ∈ C.faceGroup ν :=
    FaceChart.levi_le hs _ (show rationalPoints.map C.i m ∈
      (SubgroupFunctor.range C.i).rationalPoints from ⟨m, rfl⟩)
  have hn' : n ∈ C.faceGroup ν := by
    rw [← hzn] at hl
    exact ((C.faceGroup ν).mul_mem_cancel_left hm').mp hl
  refine ⟨m, n, hn', hn, (g⁻¹ * l)⁻¹, C.B.integralPoints.inv_mem hi, ?_⟩
  rw [hzn, mul_inv_rev, inv_inv, mul_inv_cancel_left]

include h hs in
theorem height_eq_refinement (a : Fin (C.parabolics.n + 1))
    {g : rationalPoints C.G} (hg : g ∈ C.faceGroup ν) :
    ∃ b : C.refinements ν, (C.parabolics.chart a).height g = (C.parabolics.chart b.val).height g := by
  obtain ⟨m, n, hn, hu, k, hk, rfl⟩ := C.chart_factor_mem_face ν h hs a hg
  obtain ⟨b, hb⟩ := C.exists_refining_height ν hs a
  refine ⟨b, ?_⟩
  rw [LocalParabolic.height_mul_of_mem_integralPoints _ _ hk,
    LocalParabolic.height_mul_of_mem_integralPoints _ _ hk, LocalParabolic.height_mul,
    LocalParabolic.height_mul, hb n hn hu, C.height_radical a hu]

end LocalLevi

namespace InvariantCut

omit [Finite Γ] in
/-- A proper intermediate Levi has a central direction with nonzero image
modulo the ambient center. -/
theorem exists_relative_center {L : Set D.I} (hL : InvariantCut ρ L) (hs : S ⊆ L)
    (hp : L ≠ Set.univ) (e : V ≃ₗ[ℝ] RealCocharacters D) :
    ∃ v : relativeSpace (relativeRoots e ρ Set.univ) (inside e ρ S),
      v ≠ 0 ∧ v.val ∈ inside e ρ L := by
  have hle : inside e ρ Set.univ ≤ inside e ρ L :=
    ((InvariantCut.univ ρ).inside_le_iff e).mpr (Set.subset_univ _)
  have hn : (inside e ρ Set.univ)ᗮ ⊓ inside e ρ L ≠ ⊥ := by
    intro heq
    have hu := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
    rw [heq, sup_bot_eq] at hu
    exact hp (Set.eq_univ_of_univ_subset ((hL.inside_le_iff e).mp hu.ge))
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hr : x ∈ relativeSpace (relativeRoots e ρ Set.univ) (inside e ρ S) := by
    rw [relativeSpace, centralSpace_relativeRoots]
    exact ⟨(hL.inside_le_iff e).mpr hs hx.2, hx.1⟩
  exact ⟨⟨x, hr⟩, fun h => hx0 (congrArg Subtype.val h), hx.2⟩

end InvariantCut

namespace LocalLieFamily
variable {C} (U : LocalLieFamily C e) (h : C.Integral) (ν : cocharacterLattice C.P.torus)
    (hs : S ⊆ (C.direction ν).zeros) (hd : LeviDirections ρ S) (he : InvariantFrame ρ e)
    (b : RegularParameter π ρ S) (χ : LeviClasses (U.y b) → ℂ)
local notation "R" => relativeRoots e ρ Set.univ
local notation "A" => inside e ρ S

include hd he in
/-- On a contributing coset the projection of the height to the center of
the face Levi is independent of the chamber. -/
theorem fixedCoordinate_of_face_unit (hr : U.FaceUnitRatio h ν hs b)
    (v : relativeSpace R A) (hv : v.val ∈ inside e ρ (C.direction ν).zeros) :
    (U.localBlock b χ).FixedCoordinate R v := by
  let W := fixedFlat e ρ (C.direction ν).zeros
  let u : W := ⟨v.val.val, hv⟩
  obtain ⟨X⟩ := (C.faceChart h ν).nonempty_coordinates hs hd
  intro c
  filter_upwards with t ht P Q
  obtain ⟨z, hz, k, hk, hg⟩ := U.face_factor_of_unit h ν hs b hr c t.out
    (U.mem_lattice_of_localBlock_ne_zero b χ c t ht)
  have hi (a : Fin (C.parabolics.n + 1)) :
      ⟪u.val, (LeviHeight.lift C.P C.L ρ e U.height
        ((C.parabolics.chart a).height (z * k))).val⟫ = ⟪u, X.height e z⟫ := by
    obtain ⟨d, hd'⟩ := C.height_eq_refinement ν h hs a hz
    rw [LocalParabolic.height_mul_of_mem_integralPoints _ _ hk, hd',
      ← W.inner_orthogonalProjectionOnto_eq_of_mem_left u, X.project_height U he d.val d.property]
  change ⟪v.val, (U.chamberHeight (C.chamberEquiv e) t.out P.val).val⟫ =
    ⟪v.val, (U.chamberHeight (C.chamberEquiv e) t.out Q.val).val⟫
  rw [hg, U.chamberHeight_apply, U.chamberHeight_apply]
  exact (hi _).trans (hi _).symm

include hd he in
/-- A unit relative discriminant outside any proper intermediate Levi
annihilates the full local weight, for arbitrary class coefficients. -/
theorem value_zero_of_face_unit (hr : U.FaceUnitRatio h ν hs b)
    (hp : (C.direction ν).zeros ≠ Set.univ) : U.family.value b χ = 0 := by
  obtain ⟨v, hv, hm⟩ := (C.direction ν).cut.exists_relative_center hs hp e
  have : Nonempty (parabolics R A) := ⟨C.chamber e 0⟩
  rw [← U.localBlock_value]
  exact (U.localBlock b χ).value_zero_of_fixedCoordinate hv
    (U.fixedCoordinate_of_face_unit h ν hs hd he b χ hr v hm)

end LocalLieFamily
end Langlands.Endoscopy.Weighted
