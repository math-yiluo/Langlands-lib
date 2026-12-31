import Langlands.Stabilization.Local.WeightedPadic.ChamberRealization
import Langlands.Stabilization.Local.WeightedPadic.SourceChartNormalizationProof
import Langlands.LinearAlgebra.GMFamilyGenericDisplacement

/-! # From scheme parabolics and a common compact subgroup to rational chambers -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.ChamberSystem
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Plancherel GMFamily TraceFormula.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe r v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {R : Finset B} {a : Submodule ℝ B} {D : ChamberFrame L R a}
  (C : ChamberSystem D)

private theorem normalizes (S : ↥(parabolics R a)) (m : rationalPoints M.G)
    (u : (C.P S).points) :
    (L.L.chart.i m)⁻¹ * u.val * L.L.chart.i m ∈ (C.P S).points := by
  obtain ⟨z, hz, hfix, hreg, hs⟩ := C.chambers S
  have hcon := C.contracts z hz hfix hreg S hs
  apply (hcon _).mpr
  have h := (hcon u.val).mp u.property
  have hc : Commute (L.L.chart.i m) (L.L.chart.i z) :=
    (show Commute m z from Subgroup.mem_center_iff.mp hz m).map _
  have hh := (tendsto_const_nhds (x := (L.L.chart.i m)⁻¹) |>.mul h).mul
    (tendsto_const_nhds (x := L.L.chart.i m))
  rw [mul_one, inv_mul_cancel] at hh
  refine hh.congr fun n => ?_
  rw [← mul_assoc, ← mul_assoc, (hc.inv_left.inv_right.pow_right n).eq,
    mul_assoc _ (_ ^ n) _, (hc.pow_right n).symm.eq]
  simp only [mul_assoc]

private theorem powers (S : ↥(parabolics R a)) (u : (C.P S).points) (m : rationalPoints M.G)
    (w : (C.P S).points) (n : ℕ) :
    ∃ y : (C.P S).points, (u.val * L.L.chart.i m * w.val) ^ n = L.L.chart.i (m ^ n) * y.val := by
  let y : (C.P S).points := ⟨_, (C.P S).points.mul_mem (C.normalizes S m u) w.property⟩
  have hy : u.val * L.L.chart.i m * w.val = L.L.chart.i m * y.val := by
    dsimp [y]
    group
  rw [hy]
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨⟨_, (C.P S).points.mul_mem (C.normalizes S m x) y.property⟩, ?_⟩
    rw [pow_succ, hx, pow_succ, map_mul]
    group

omit [FiniteDimensional ℝ B] in
private theorem height_loc (D : ChamberFrame L R a) : IsLocallyConstant D.height := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have h := (IsLocallyConstant.iff_eventually_eq _).mp (Weighted.twistedHeight M.α).loc x
  filter_upwards [h] with y hy
  apply D.separates
  intro χ
  rw [D.pair_height, D.pair_height]
  exact congrFun (congrArg Subtype.val (congrArg
    ((Weighted.twistedHeight M.α).origin + ·) hy)) χ

/-- The compact part of a parabolic has zero projected Levi height. -/
theorem height_zero (S : ↥(parabolics R a)) (u : (C.P S).points) (m : rationalPoints M.G)
    (w : (C.P S).points) (hk : u.val * L.L.chart.i m * w.val ∈ C.K) : D.height m = 0 := by
  let Q := (fun q : rationalPoints M.G × (C.P S).points => L.L.chart.i q.1 * q.2.val) ⁻¹'
    (C.K : Set (rationalPoints X.G))
  have hQ : IsCompact Q := by
    unfold Q
    simp_rw [L.L.points]
    exact (C.P S).product.isCompact_preimage C.compact
  have : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  have hf : (Set.range fun x : Q => D.height x.val.1).Finite :=
    ((height_loc D).comp_continuous (continuous_fst.comp continuous_subtype_val)).range_finite
  by_contra hm
  have hi : Function.Injective (fun n : ℕ => (n : ℝ) • D.height m) :=
    (smul_left_injective ℝ hm).comp Nat.cast_injective
  apply Set.infinite_range_of_injective hi
  apply hf.subset
  rintro _ ⟨n, rfl⟩
  obtain ⟨y, hy⟩ := C.powers S u m w n
  refine ⟨⟨(m ^ n, y), show L.L.chart.i (m ^ n) * y.val ∈ C.K from
    hy ▸ C.K.pow_mem hk n⟩, ?_⟩
  change D.height (m ^ n) = (n : ℝ) • D.height m
  clear hy y
  induction n with
  | zero => simp [ChamberFrame.height]
  | succ n ih => rw [pow_succ, D.height_mul, ih, Nat.cast_succ, add_smul, one_smul]

private theorem compare (S T : ↥(parabolics R a)) {m n : rationalPoints M.G}
    {u : (C.P S).points} {w : (C.P T).points} {k l : C.K}
    (h : L.L.chart.i m * u.val * k.val = L.L.chart.i n * w.val * l.val) :
    u.val⁻¹ * L.L.chart.i (m⁻¹ * n) * w.val ∈ C.K := by
  have he : u.val⁻¹ * L.L.chart.i (m⁻¹ * n) * w.val = k.val * l.val⁻¹ := by
    calc
      _ = (L.L.chart.i m * u.val)⁻¹ * (L.L.chart.i n * w.val) := by
        rw [map_mul, map_inv]
        group
      _ = _ := by rw [eq_mul_inv_iff_mul_eq.mpr h]; group
  rw [he]
  exact C.K.mul_mem k.property (C.K.inv_mem l.property)

private def component (S : ↥(parabolics R a)) (g : rationalPoints X.G) :=
  (C.factor S g).choose

private theorem component_spec (S : ↥(parabolics R a)) (g : rationalPoints X.G) :
    ∃ (u : (C.P S).points) (k : C.K), g = L.L.chart.i (C.component S g) * u.val * k.val :=
  (C.factor S g).choose_spec

private theorem height_component (S : ↥(parabolics R a)) (m : rationalPoints M.G)
    (u : (C.P S).points) (k : C.K) :
    D.height (C.component S (L.L.chart.i m * u.val * k.val)) = D.height m := by
  obtain ⟨w, l, h⟩ := C.component_spec S (L.L.chart.i m * u.val * k.val)
  have hh := C.height_zero S u⁻¹ _ w (C.compare S S h)
  rwa [D.height_inv_mul, sub_eq_zero] at hh

private theorem positive_component (g : rationalPoints X.G) (S T : ↥(parabolics R a)) (v : a)
    (hv : IsAdjacentAlong R a S.val T.val v) :
    ∃ r : ℝ, 0 ≤ r ∧ D.height (C.component T g) - D.height (C.component S g) = r • v := by
  obtain ⟨u, k, hk⟩ := C.component_spec S g
  obtain ⟨w, l, hl⟩ := C.component_spec T g
  rw [← D.height_inv_mul]
  exact C.positive S T v hv u⁻¹ _ w (C.compare S T (hk.symm.trans hl))

private def relativeHeight (S : ↥(parabolics R a)) (g : rationalPoints X.G) : relativeSpace R a :=
  D.relativeProject (localHeight M.G (C.component S g)).toAdd

private theorem relativeHeight_val (S : ↥(parabolics R a)) (g : rationalPoints X.G) :
    (C.relativeHeight S g).val = (D.height (C.component S g)).val -
      (centralSpace R).starProjection (D.height (C.component S g)).val := rfl

private theorem relativeHeight_positive (g : rationalPoints X.G) (S T : ↥(parabolics R a))
    (v : a) (hv : IsAdjacentAlong R a S.val T.val v) :
    ∃ r : ℝ, 0 ≤ r ∧
      Submodule.inclusion inf_le_left (C.relativeHeight T g - C.relativeHeight S g) = r • v := by
  obtain ⟨r, hr, he⟩ := C.positive_component g S T v hv
  have hperp : v.val ∈ (centralSpace R)ᗮ := by
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv.1).1
    have hs : S.val ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp S.property).1
    exact restrictedRoot_mem_orthogonal_centralSpace (centralSpace_le_of_isLeviSpace D.flat) (hs hα)
  have hz : (centralSpace R).starProjection v.val = 0 :=
    congrArg Subtype.val (Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hperp)
  refine ⟨r, hr, Subtype.ext ?_⟩
  change (C.relativeHeight T g).val - (C.relativeHeight S g).val = (r • v).val
  rw [C.relativeHeight_val, C.relativeHeight_val, sub_sub_sub_comm, ← map_sub]
  change (D.height (C.component T g) - D.height (C.component S g)).val -
    (centralSpace R).starProjection (D.height (C.component T g) - D.height (C.component S g)).val = _
  rw [he, Submodule.coe_smul_of_tower, map_smul, hz, smul_zero, sub_zero]

variable [CharZero F]

private theorem normalized (S : ↥(parabolics R a)) :
    ∃ J : SourceLevi X M, (∃ f : J.L.P ≅ (C.P S).P, f.hom ≫ (C.P S).incl = J.L.incl) ∧
      J.L.levi ≫ J.L.incl = L.L.levi ≫ L.L.incl ∧ J.L.chart.j = L.L.chart.j ∧
      J.L.chart.U = (C.P S).points ∧ J.L.chart.K = C.K := by
  let Q := (C.P S).toCoordinates C.K C.compact C.isOpen
  have hi : Q.chart.i = L.L.chart.i := by
    ext m
    rw [Q.points, L.L.points, show Q.levi ≫ Q.incl = L.L.levi ≫ L.L.incl from (C.P S).inclusion]
  have hj : Q.chart.j = L.L.chart.j := by
    funext m
    rw [Q.origin, L.L.origin, hi]
    rfl
  have hf : ∀ g, ∃ (m : rationalPoints M.G) (u : Q.chart.U) (k : C.K),
      g = Q.chart.i m * u.val * k.val := by
    rw [hi]
    exact C.factor S
  obtain ⟨J, f, h, hlevi, horigin, hu, hk⟩ :=
    (sourceChartNormalization L).1 Q (C.P S).inclusion hj C.K C.compact hf
  exact ⟨J, ⟨f, h⟩, hlevi.trans (C.P S).inclusion, horigin.trans hj, hu, hk⟩

private def chart (S : ↥(parabolics R a)) : SourceLevi X M := (C.normalized S).choose

private theorem chart_i (S : ↥(parabolics R a)) : (C.chart S).L.chart.i = L.L.chart.i := by
  ext m
  rw [(C.chart S).L.points, L.L.points,
      show (C.chart S).L.levi ≫ (C.chart S).L.incl = _ from (C.normalized S).choose_spec.2.1]

private theorem chart_j (S : ↥(parabolics R a)) : (C.chart S).L.chart.j = L.L.chart.j :=
  (C.normalized S).choose_spec.2.2.1

private theorem chart_U (S : ↥(parabolics R a)) : (C.chart S).L.chart.U = (C.P S).points :=
  (C.normalized S).choose_spec.2.2.2.1

private theorem chart_K (S : ↥(parabolics R a)) : (C.chart S).L.chart.K = C.K :=
  (C.normalized S).choose_spec.2.2.2.2

private def arthurHeights : ArthurHeights X.α M.α R a where
  base := C.base
  parabolic S := (C.chart S).L
  sameLevi S := (C.chart_i S).trans (C.chart_i _).symm
  sameSpace S := (C.chart_j S).trans (C.chart_j _).symm
  sameCompact S := (C.chart_K S).trans (C.chart_K _).symm
  openCompact := by rw [C.chart_K]; exact C.isOpen
  factor := by
    intro S
    rw [C.chart_U, C.chart_K, C.chart_i]
    exact C.factor S
  project := D.relativeProject
  height := C.relativeHeight
  height_eq := by
    intro S m
    rw [C.chart_U, C.chart_K, C.chart_i]
    intro u k
    apply Subtype.ext
    rw [C.relativeHeight_val, C.height_component]
    rfl
  roots := D.roots
  flat := D.flat
  covers := by
    intro J hi hj
    obtain ⟨S, f, hf⟩ := C.covers J (hi.trans (C.chart_i _)) (hj.trans (C.chart_j _))
    obtain ⟨d, hd⟩ := (C.normalized S).choose_spec.1
    exact ⟨S, d.trans f, (Category.assoc d.hom f.hom J.incl).trans
      ((congrArg (d.hom ≫ ·) hf).trans hd)⟩
  maximal := by rw [C.chart_K]; exact C.maximal
  onto := D.relativeProject_surjective
  invariant := D.relativeProject_eq
  positive := C.relativeHeight_positive

variable {E : Type v} [AddCommGroup E] [Module ℝ E]
  {Λ : AddSubgroup E} (e : Weighted.HeightImage M.α ≃+ Λ) (full : FullLattice Λ)

/-- Normalize the parabolics using the given compact subgroup and extend the heights
in the prescribed lattice coordinates. -/
def toRationalChambers : RationalChambers L e R a where
  A := C.arthurHeights
  measures S := (C.chart S).measures
  inclusions S := (C.normalized S).choose_spec.2.1
  origins := C.chart_j
  baseRadical := (C.chart_U C.base).trans C.baseRadical
  distinct := fun S T h => C.distinct ((C.chart_U S).symm.trans (h.trans (C.chart_U T)))
  realize := D.realize e full
  relative := D.realize_relative e full
  agrees m := by rw [D.realize_height]; exact D.sub_relativeProject _
  chambers := by
    intro S
    obtain ⟨m, hm, hf, hreg, hs⟩ := C.chambers S
    refine ⟨m, hm, hf, ?_⟩
    rw [D.realize_height]
    exact ⟨hreg, hs⟩
  contracts := by
    intro m hm hf
    rw [D.realize_height]
    dsimp only
    intro hreg S hs
    change ∀ u, u ∈ (C.chart S).L.chart.U ↔ _
    rw [C.chart_U]
    exact C.contracts m hm hf hreg S hs

@[simp] theorem toRationalChambers_height (m : rationalPoints M.G) :
    (C.toRationalChambers e full).realize (e ((Weighted.twistedHeight M.α).height m)).val =
      D.height m := D.realize_height e full m

@[simp] theorem toRationalChambers_U (S : ↥(parabolics R a)) :
    ((C.toRationalChambers e full).A.parabolic S).chart.U = (C.P S).points := C.chart_U S

@[simp] theorem toRationalChambers_K (S : ↥(parabolics R a)) :
    ((C.toRationalChambers e full).A.parabolic S).chart.K = C.K := C.chart_K S

@[simp] theorem toRationalChambers_base :
    (C.toRationalChambers e full).A.base = C.base := rfl

#check toRationalChambers

end Langlands.Stabilization.Local.WeightedPadic.ChamberSystem
