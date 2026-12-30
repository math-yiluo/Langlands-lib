import Langlands.Endoscopy.SimultaneousTransfer.RegularCompact

/-! # Stability of full geometric stabilizers along a regular slice -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Matrix Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology GaloisPointComparison
open scoped PointInstances
open StableRepresentatives
open private RegularModel.geometric_power from Langlands.Endoscopy.SimultaneousTransfer.CentralizerTorus
open private RegularSlice.diagonal_embedding from Langlands.Endoscopy.SimultaneousTransfer.StableCompact

namespace RegularSlice
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 100000

section Matrices
variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

private theorem commute_of_diag {X A B : GL n K} (ha : A.val.IsDiag) (hb : B.val.IsDiag)
    (he : ∀ i j, A.val.diag i = A.val.diag j → B.val.diag i = B.val.diag j)
    (hx : X * A = A * X) : X * B = B * X := by
  have h : X.val * A.val = A.val * X.val := congrArg Units.val hx
  rw [← ha.diagonal_diag] at h
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, ← hb.diagonal_diag]
  ext i j
  have hij := congrArg (fun M : Matrix n n K => M i j) h
  rw [mul_diagonal, diagonal_mul, mul_comm] at hij ⊢
  by_cases hz : X.val i j = 0
  · rw [hz, mul_zero, mul_zero]
  rw [he j i (mul_right_cancel₀ hz hij)]

variable [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] [CharZero K]
  {P : Type*} [TopologicalSpace P]

omit [CharZero K] [IsTopologicalRing K] in
private theorem commute_near (A : P → GL n K) (ha : Continuous A) (p : P)
    (hp : (A p).val.IsDiag) : ∀ᶠ w in 𝓝 p, (A w).val.IsDiag →
      ∀ X : GL n K, X * A w = A w * X → X * A p = A p * X := by
  have hc := (Units.continuous_val.comp ha).matrix_diag
  have he : ∀ᶠ w in 𝓝 p, ∀ i j, (A w).val.diag i = (A w).val.diag j →
      (A p).val.diag i = (A p).val.diag j := by
    simp only [eventually_all]
    intro i j
    by_cases hij : (A p).val.diag i = (A p).val.diag j
    · exact Eventually.of_forall fun _ _ => hij
    have h := (((continuous_apply i).comp hc).continuousAt (x := p)).ne_iff_eventually_ne
      ((continuous_apply j).comp hc).continuousAt
    filter_upwards [h.mp hij] with w hw
    exact fun e => (hw e).elim
  filter_upwards [he] with w hw
  exact fun hd _ => commute_of_diag hd hp hw

private theorem commute_power_near (A : P → GL n K) (ha : Continuous A) (p : P) (hp : A p = 1)
    {m : ℕ} (hm : 0 < m) : ∀ᶠ w in 𝓝 p, (A w).val.IsDiag →
      ∀ X : GL n K, X * A w ^ m = A w ^ m * X → X * A w = A w * X := by
  let z (w : P) := (A w).val.diag
  have hz : Continuous z := (Units.continuous_val.comp ha).matrix_diag
  have he : ∀ᶠ w in 𝓝 p, ∀ i j, MatrixRecovery.powerSlope m (z w i) (z w j) ≠ 0 := by
    simp only [eventually_all]
    intro i j
    have h : Continuous (fun w => MatrixRecovery.powerSlope m (z w i) (z w j)) :=
      continuous_finsetSum _ fun k _ =>
        (((continuous_apply i).comp hz).pow _).mul (((continuous_apply j).comp hz).pow _)
    apply ((h.continuousAt (x := p)).ne_iff_eventually_ne continuousAt_const).mp
    simp [z, hp, MatrixRecovery.powerSlope, hm.ne']
  filter_upwards [he] with w hw
  intro hd X hx
  have eq : (A w ^ m).val = diagonal (z w ^ m) := by
    rw [Units.val_pow_eq_pow_val, ← diagonal_pow, show diagonal (z w) = _ from hd.diagonal_diag]
  apply commute_of_diag (by rw [eq]; exact isDiag_diagonal _) hd _ hx
  intro i j hij
  rw [eq, diag_diagonal, Pi.pow_apply, Pi.pow_apply] at hij
  have h := hw i j
  unfold MatrixRecovery.powerSlope at h
  have hh := geom_sum₂_mul (z w i) (z w j) m
  rw [hij, sub_self] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h)

variable {G : Type*} [Group G] [TopologicalSpace G] {σ : G →* G} {R : G →* GL n K}

theorem DiagonalPower.fixed_near (L : DiagonalPower σ R) (hc : Continuous R)
    (hi : Function.Injective R) : ∀ᶠ z in 𝓝 (1 : G), σ z = z →
      ∀ x, x⁻¹ * z * σ x = z → σ x = x := by
  let A := fun z => R z ^ L.m * L.S
  have ha : A 1 = L.S := by simp [A]
  filter_upwards [commute_near A ((hc.pow _).mul continuous_const) 1 (by rw [ha]; exact L.diagonal),
    commute_power_near R hc 1 (map_one _) L.positive] with z hs hr
  intro hz x hx
  have hd := L.fixed z hz
  have hd' : (A z).val.IsDiag := by
    unfold A
    rw [Units.val_mul, Units.val_pow_eq_pow_val, ← hd.diagonal_diag, ← L.diagonal.diagonal_diag,
      diagonal_pow, diagonal_mul_diagonal]
    exact isDiag_diagonal _
  have eq : R x * A z = A z * R x := by
    have h := L.product_eq hz x
    have h1 := L.product_eq hz 1
    simp only [map_one, inv_one, one_mul, mul_one] at h1
    rw [hx, h1] at h
    simpa [A, mul_assoc] using congrArg (R x * ·) h
  have e := hs hd' (R x) eq
  rw [ha] at e
  have h : R x * R z ^ L.m = R z ^ L.m * R x := by
    apply mul_right_cancel (b := L.S)
    rw [mul_assoc, mul_assoc, e]
    simpa only [A, mul_assoc] using eq
  have h' : x * z = z * x := hi (by rw [map_mul, map_mul, hr hd _ h])
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, h'] at hx
  exact mul_left_cancel hx

end Matrices

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p : rationalPoints G}
local notation "K" => AlgebraicClosure F
local notation "GK" => baseChanged F (AlgebraicClosure F) G
local notation "up" => rationalExtend F (AlgebraicClosure F) G
local notation "BC" => GroupScheme.baseChange (baseMap F (AlgebraicClosure F))
local notation "action" => rationalPoints.map (CategoryTheory.Functor.map (BC)
  (CategoryTheory.Iso.hom (adjointAt α p)))

/-- The full twisted stabilizer of a rational point after scalar extension. -/
def geometricStabilizer (α : G ≅ G) (p : rationalPoints G) : Subgroup (rationalPoints GK) :=
  (twistK α).centralizer (up p)

theorem geometricStabilizer_comm (m : RegularModel α p) :
    IsMulCommutative (geometricStabilizer α p) := by
  have : IsCommMonObj m.Z.X := m.commutative
  have : IsCommMonObj ((BC).obj m.Z).X :=
    Functor.isCommMonObj_obj (F := Over.pullback (baseMap F K)) (M := m.Z.X)
  refine ⟨⟨fun x y => Subtype.ext ?_⟩⟩
  obtain ⟨a, ha⟩ := mem_range_of_fixed m.represents x.val ((conj_eq_self_iff _ _ _).mp x.property)
  obtain ⟨b, hb⟩ := mem_range_of_fixed m.represents y.val ((conj_eq_self_iff _ _ _).mp y.property)
  change x.val * y.val = y.val * x.val
  rw [← ha, ← hb]
  exact (Commute.all a b).map _

private theorem geometric_diagonal [IsAffine (GK).X.left] [LocallyOfFiniteType (GK).X.hom]
    (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α)
    (m : RegularModel α p) [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] :
    letI : TopologicalSpace (rationalPoints GK) := rationalPointTopology K (GK).X
    ∃ (N : ℕ) (R : rationalPoints GK →* GL (Fin N) K), IsClosedEmbedding R ∧
      Nonempty (DiagonalPower action R) := by
  let : TopologicalSpace (rationalPoints GK) := rationalPointTopology K (GK).X
  have : IsAffineHom (GK).X.hom := hG.baseChange_toAlgebraicClosure.isAffineHom
  obtain ⟨B, T, i, j, hp, e, d, hb, ht⟩ := m.semisimple
  obtain ⟨k, hk, s, hs⟩ := RegularModel.geometric_power hα p
  obtain ⟨D⟩ := InvariantBorelDirection.exists_of_inner_power
    hG.baseChange_toAlgebraicClosure hp hb ht hk hs
  obtain ⟨N, R, hR, hd⟩ := RegularSlice.diagonal_embedding (G := GK) (T := T) hp.2.1.1 j
  have hin : ∃ t, rationalPoints.map j t = s := by
    apply SubgroupFunctor.mem_range.mp
    rw [D.torus.2]
    apply Dynamic.mem_centralizer_of_comp_innerIso_hom_eq
    rw [← hs]
    clear hs hk
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', Iso.trans_hom, ← Category.assoc, ih, D.fixed]
  obtain ⟨t, ht⟩ := hin
  refine ⟨N, R, hR, ⟨⟨k, hk, R s, ?_, ht ▸ hd t, ?_, ?_⟩⟩⟩
  · intro x
    have h (n : ℕ) : action^[n] x = rationalPoints.map
        ((fun r : GK ≅ GK => r ≪≫ (BC).mapIso (adjointAt α p))^[n] (Iso.refl _)).hom x := by
      induction n with
      | zero => simp [rationalPoints.map_apply]
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Iso.trans_hom,
          Functor.mapIso_hom]
        simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    rw [h, hs, rationalPoints.map_apply, comp_innerIso_hom, constantPoint_self, map_mul, map_mul, map_inv]
  · rw [← ht, ← map_inv, ← map_inv]
    exact hd t⁻¹
  · have hr : (endomorphismFixedSubgroup ((BC).mapIso (adjointAt α p)).hom).IsRepresentedBy
        ((BC).map m.i) := by
      rw [Functor.mapIso_hom, FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
      exact m.represents.baseChange _
    have : IsCommMonObj m.Z.X := m.commutative
    have : IsCommMonObj ((BC).obj m.Z).X :=
      Functor.isCommMonObj_obj (F := Over.pullback (baseMap F K)) (M := m.Z.X)
    intro z hz
    obtain ⟨u, hu⟩ := SubgroupFunctor.mem_range.mp (D.fixed_le_torus hr _
      ((mem_endomorphismFixedSubgroup _ z).mpr hz))
    rw [← hu]
    exact hd u

private theorem fixed_translate (z : rationalPoints G) (x : rationalPoints GK) :
    x ∈ geometricStabilizer α (z * p) ↔ x⁻¹ * up z * action x = up z := by
  have he : action x = up p * (x ≫ ((BC).map α.hom).hom.hom) * (up p)⁻¹ := by
    rw [rationalPoints.map_apply, adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom,
      rationalExtend_eq_baseChangeBasePoint, Grp.comp_hom_hom, ← Category.assoc,
      comp_innerIso_hom, constantPoint_self]
  change (twistK α).conj x (up (z * p)) = up (z * p) ↔ _
  rw [twistK_conj, map_mul, he]
  simp only [← mul_assoc, mul_inv_eq_iff_eq_mul]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [CharZero F]

/-- On the slice obtained by small translations in the rational stabilizer,
even the full stabilizer over the algebraic closure stays unchanged. -/
theorem geometricStabilizer_near (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α)
    (m : RegularModel α p) : ∀ᶠ z in 𝓝 (1 : rationalPoints G),
      z ∈ (rationalTwist α).centralizer p →
      geometricStabilizer α (z * p) = geometricStabilizer α p := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  have : NonarchimedeanRing F := by
    convert! ValuativeRel.nonarchimedeanRing F using 1
    exact Valuation.toTopologicalSpace_eq (ValuativeRel.valuation F)
  let := spectralNorm.normedField F K
  let := spectralNorm.normedAlgebra F K
  have : IsAffineHom (GK).X.hom := hG.baseChange_toAlgebraicClosure.isAffineHom
  have : IsAffine (GK).X.left := isAffine_of_isAffineHom (GK).X.hom
  have : LocallyOfFiniteType (GK).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F K))
    infer_instance
  let : TopologicalSpace (rationalPoints GK) := rationalPointTopology K (GK).X
  obtain ⟨N, R, hR, ⟨L⟩⟩ := geometric_diagonal hG hα m
  have hu : Continuous up := (closed_extend (J := G) (algebraMap_isometry F K).isClosedEmbedding).continuous
  have ht := hu.tendsto 1
  rw [map_one] at ht
  filter_upwards [ht.eventually (L.fixed_near hR.continuous hR.injective)] with z h
  intro hz
  have hm : up z ∈ geometricStabilizer α p := by
    change (twistK α).conj (up z) (up p) = up p
    rw [← conj_ext, show (rationalTwist α).conj z p = p from hz]
  have hfix : action (up z) = up z := (conj_eq_self_iff _ _ _).mp hm
  ext x
  rw [fixed_translate]
  constructor
  · exact fun hx => (conj_eq_self_iff _ _ _).mpr (h hfix _ hx)
  intro hx
  obtain ⟨⟨comm⟩⟩ := geometricStabilizer_comm m
  have hc : x * up z = up z * x :=
    congrArg Subtype.val (comm ⟨x, hx⟩ ⟨_, hm⟩)
  rw [show action x = x from (conj_eq_self_iff _ _ _).mp hx, mul_assoc, ← hc, inv_mul_cancel_left]

end RegularSlice
end Langlands.Endoscopy.SimultaneousTransfer
