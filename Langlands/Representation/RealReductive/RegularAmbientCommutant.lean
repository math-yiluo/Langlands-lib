import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.CartanFrameCompact
import Langlands.Representation.RealReductive.RegularCartanIncidence
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Ring.Action.ConjAct

/-! # The ambient commutant of a regular element -/

noncomputable section

open Filter LinearMap Module Set
open scoped Matrix Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "ι" => Fin (finrank ℝ R.lieAlgebra)
local notation "b" => Module.finBasis ℝ R.lieAlgebra
local notation "E" => (ι → A) × A
local notation "adA" => LieAlgebra.ad ℝ A

open private range_adjointFixedSpaceMap_and_isCompl eventually_range_adjointFixedSpaceMap_le_fixedSubalgebra
  from Langlands.Representation.RealReductive.RegularFixedCartan

/-- The subspace of the ambient algebra commuting with the given Lie subalgebra. -/
def ambientCommutant (h : LieSubalgebra ℝ R.lieAlgebra) : Submodule ℝ A :=
  ⨅ X : h, ker (adA ((X : R.lieAlgebra) : A))

theorem mem_ambientCommutant {h : LieSubalgebra ℝ R.lieAlgebra} {a : A} :
    a ∈ R.ambientCommutant h ↔ ∀ X ∈ h, Commute (X : A) a := by
  simp only [ambientCommutant, Submodule.mem_iInf, LinearMap.mem_ker, LieAlgebra.ad_apply,
    LieRing.of_associative_ring_bracket, sub_eq_zero, commute_iff_eq, Subtype.forall]

private def ambientConjugation (a : Aˣ) : A ≃ₐ[ℝ] A where
  __ := MulSemiringAction.toRingEquiv (ConjAct Aˣ) A (ConjAct.toConjAct a)
  commutes' r := by
    change (a : A) * algebraMap ℝ A r * (↑a⁻¹ : A) = algebraMap ℝ A r
    rw [← Algebra.commutes, mul_assoc, a.mul_inv, mul_one]

private theorem finrank_ambientCommutant_conj (g : G) (h : LieSubalgebra ℝ R.lieAlgebra) :
    finrank ℝ (R.ambientCommutant (R.conjSubalgebra g h)) = finrank ℝ (R.ambientCommutant h) := by
  let e := ambientConjugation (R.toUnits g)
  have he (X : R.lieAlgebra) : e (X : A) = (R.adjoint g X : A) :=
    (R.coe_adjoint_apply g X).symm
  have hmap : (R.ambientCommutant h).map e.toLinearEquiv.toLinearMap =
      R.ambientCommutant (R.conjSubalgebra g h) := by
    ext x
    rw [Submodule.mem_map, R.mem_ambientCommutant]
    constructor
    · rintro ⟨y, hy, rfl⟩ _ ⟨X, hX, rfl⟩
      change Commute (R.adjoint g X : A) (e y)
      rw [← he]
      exact (R.mem_ambientCommutant.mp hy X hX).map e
    · intro hx
      refine ⟨e.symm x, R.mem_ambientCommutant.mpr ?_, e.apply_symm_apply x⟩
      intro X hX
      have hc := hx _ ⟨X, hX, rfl⟩
      change Commute (R.adjoint g X : A) x at hc
      rw [← he] at hc
      simpa only [e.symm_apply_apply] using hc.map e.symm
  rw [← hmap, LinearEquiv.finrank_map_eq]

private def jointBracketBasis (i j : ι) : A →ₗ[ℝ] E :=
  ((LinearMap.single ℝ (fun _ : ι => A) i).comp (adA (b j : A))).prod 0

private def bracketRight (a : A) : R.lieAlgebra →ₗ[ℝ] A :=
  (LinearMap.mulRight ℝ a - LinearMap.mulLeft ℝ a).comp R.lieAlgebra.incl.toLinearMap

private theorem bracketRight_apply (a : A) (X : R.lieAlgebra) :
    R.bracketRight a X = ⁅(X : A), a⁆ := rfl

private def jointCommutator (x : A) : A →ₗ[ℝ] E :=
  (∑ i : ι, ∑ j : ι, (R.fixedSpaceNumeratorMatrix j i).val x • R.jointBracketBasis i j) +
    (0 : A →ₗ[ℝ] (ι → A)).prod (adA x)

private theorem jointCommutator_apply (g : G) (a : A) :
    R.jointCommutator (R.toUnits g : A) a =
      ((fun i => ⁅(R.adjointFixedSpaceMap g (b i) : A), a⁆), ⁅(R.toUnits g : A), a⁆) := by
  classical
  refine Prod.ext (funext fun i => ?_) ?_
  · have hb := (b).sum_repr (R.adjointFixedSpaceMap g (b i))
    have he (j : ι) : (R.fixedSpaceNumeratorMatrix j i).val (R.toUnits g) =
        (b).repr (R.adjointFixedSpaceMap g (b i)) j := by
      have h := congrArg (fun M : Matrix ι ι ℝ => M j i) (R.fixedSpaceNumeratorMatrix_eval g)
      exact h.trans (LinearMap.toMatrix_apply b b _ j i)
    let ev : E →ₗ[ℝ] A := (LinearMap.proj i).comp (LinearMap.fst ℝ (ι → A) A)
    have hterm (k j : ι) :
        ev (R.jointBracketBasis k j a) = if i = k then ⁅(b j : A), a⁆ else 0 := by
      change (Pi.single k ⁅(b j : A), a⁆ : ι → A) i = _
      simp [Pi.single_apply]
    have hzero : ev (((0 : A →ₗ[ℝ] (ι → A)).prod (adA (R.toUnits g : A))) a) = 0 := rfl
    change ev (R.jointCommutator (R.toUnits g : A) a) = _
    simp only [jointCommutator, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_add, map_sum, map_smul, hterm, hzero, add_zero]
    rw [Finset.sum_comm]
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, he]
    simpa only [map_sum, map_smul, bracketRight_apply] using congrArg (R.bracketRight a) hb
  · simp [jointCommutator, jointBracketBasis, Prod.snd_sum]

private theorem ambientCommutant_le_ker_jointCommutator_exp_smul {X : R.lieAlgebra}
    (hX : X ∈ R.lieRegularSet) : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      R.ambientCommutant (LieSubalgebra.engel ℝ X) ≤
        ker (R.jointCommutator (R.toUnits (R.exp (t • X)) : A)) := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  filter_upwards [eventually_range_adjointFixedSpaceMap_le_fixedSubalgebra R hX] with t ht a ha
  have hc := R.mem_ambientCommutant.mp ha
  rw [LinearMap.mem_ker, R.jointCommutator_apply, Prod.mk_eq_zero]
  constructor
  · funext i
    exact sub_eq_zero.mpr (hc _ (ht (mem_range_self _ _))).eq
  · rw [R.coe_toUnits_exp, SetLike.val_smul]
    exact sub_eq_zero.mpr ((hc X (LieSubalgebra.self_mem_engel _ _)).smul_left t).exp_left.eq

private theorem ker_jointCommutator_le_ambientCommutant (hR : R.IsConnectedRealPoints)
    {g : G} (hg : R.IsRegular g) :
    ker (R.jointCommutator (R.toUnits g : A)) ≤ R.ambientCommutant (R.fixedSubalgebra g) := by
  intro a ha
  have h := (range_adjointFixedSpaceMap_and_isCompl R hR hg).1
  rw [R.mem_ambientCommutant]
  intro X hX
  change X ∈ (R.fixedSubalgebra g).toSubmodule at hX
  obtain ⟨Y, rfl⟩ := LinearMap.mem_range.mp (h.symm ▸ hX)
  rw [LinearMap.mem_ker, R.jointCommutator_apply, Prod.mk_eq_zero] at ha
  have hb (i : ι) : ⁅(R.adjointFixedSpaceMap g (b i) : A), a⁆ = 0 := congrFun ha.1 i
  apply sub_eq_zero.mp
  change R.bracketRight a (R.adjointFixedSpaceMap g Y) = 0
  have hY := congrArg (fun Z => R.bracketRight a (R.adjointFixedSpaceMap g Z)) ((b).sum_repr Y)
  rw [← hY]
  simp only [map_sum, map_smul, bracketRight_apply, hb, smul_zero, Finset.sum_const_zero]

private theorem dual_jointCommutator_mem_polynomialFunctions (a : A) (ℓ : Module.Dual ℝ E) :
    (fun x => ℓ (R.jointCommutator x a)) ∈ polynomialFunctions A := by
  let L : A →ₗ[ℝ] E := (0 : A →ₗ[ℝ] (ι → A)).prod
    (LinearMap.mulRight ℝ a - LinearMap.mulLeft ℝ a)
  have he (x : A) : ℓ (R.jointCommutator x a) =
      (∑ i : ι, ∑ j : ι, (R.fixedSpaceNumeratorMatrix j i).val x *
        ℓ (R.jointBracketBasis i j a)) + ℓ (L x) := by
    simp only [jointCommutator, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_add, map_sum,
      map_smul, smul_eq_mul]
    rfl
  have hs : (∑ i : ι, ∑ j : ι, (R.fixedSpaceNumeratorMatrix j i).val *
        fun _ : A => ℓ (R.jointBracketBasis i j a)) ∈ polynomialFunctions A :=
    Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ =>
      Subalgebra.mul_mem _ (R.fixedSpaceNumeratorMatrix j i).property
        (const_mem_polynomialFunctions _)
  convert Subalgebra.add_mem _ hs (dual_mem_polynomialFunctions (ℓ.comp L)) using 1
  funext x
  simpa only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, LinearMap.comp_apply] using he x

private theorem det_mem_polynomialFunctions {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (proj : E →ₗ[ℝ] V) (s : V →ₗ[ℝ] A) :
    (fun x => (proj.comp ((R.jointCommutator x).comp s)).det) ∈ polynomialFunctions A := by
  let B := Module.finBasis ℝ V
  let M := Matrix.of fun i j =>
    (⟨fun x => B.coord i (proj (R.jointCommutator x (s (B j)))),
      R.dual_jointCommutator_mem_polynomialFunctions (s (B j)) ((B.coord i).comp proj)⟩ :
      polynomialFunctions A)
  have hM (x : A) : (polynomialFunctionEval x).mapMatrix M =
      LinearMap.toMatrix B B (proj.comp ((R.jointCommutator x).comp s)) := by
    ext i j
    change B.coord i _ = _
    rw [LinearMap.toMatrix_apply, Module.Basis.coord_apply]
    rfl
  convert M.det.property using 1
  funext x
  rw [← LinearMap.det_toMatrix B, ← hM, ← (polynomialFunctionEval x).map_det]
  rfl

private theorem polynomial_eq_zero_of_eventually_exp_smul_near (hR : R.IsConnectedRealPoints)
    {p : A → ℝ} (hp : p ∈ polynomialFunctions A) (X₀ : R.lieAlgebra)
    (hsmall : ∀ᶠ X in 𝓝 X₀, ∀ᶠ t : ℝ in 𝓝[≠] 0,
      p (R.toUnits (R.exp (t • X)) : A) = 0) :
    ∀ g : G, p (R.toUnits g : A) = 0 := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := moduleNormedRing_completeSpace A
  let f (X : R.lieAlgebra) := p (R.toUnits (R.exp X) : A)
  have hnear : ∀ᶠ X in 𝓝 X₀, f X = 0 := hsmall.mono fun X hx => by
    let c (t : ℝ) : A := (R.toUnits (R.exp (t • X)) : A)
    have hc : AnalyticOnNhd ℝ c univ := by
      intro t _
      simp only [c, R.coe_toUnits_exp, SetLike.val_smul]
      exact (NormedSpace.exp_analytic _).comp (analyticAt_id.smul analyticAt_const)
    have he := (analyticOnNhd_comp_of_mem_polynomialFunctions hc hp).eq_of_frequently_eq
      analyticOnNhd_const hx.frequently
    simpa only [f, c, one_smul] using congrFun he 1
  have hall (Y : R.lieAlgebra) : f Y = 0 := by
    let L (t : ℝ) := X₀ + t • (Y - X₀)
    let c (t : ℝ) : A := (R.toUnits (R.exp (L t)) : A)
    have hL : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    have hL₀ : L 0 = X₀ := by simp [L]
    have hz : ∀ᶠ t : ℝ in 𝓝 0, p (c t) = 0 :=
      hL.continuousAt.eventually (hL₀.symm ▸ hnear)
    have hc : AnalyticOnNhd ℝ c univ := by
      intro t _
      simp only [c, L, R.coe_toUnits_exp, AddMemClass.coe_add, SetLike.val_smul]
      exact (NormedSpace.exp_analytic _).comp
        (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
    have he := (analyticOnNhd_comp_of_mem_polynomialFunctions hc hp).eq_of_eventuallyEq
      analyticOnNhd_const hz
    simpa [f, c, L, add_sub_cancel] using congrFun he 1
  exact R.polynomial_eq_zero_of_eventually_exp_smul_lieRegular hR hp
    (fun X _ => Eventually.of_forall fun t => hall (t • X))

/-- An ambient element commuting with the fixed Lie algebra of a regular element
commutes with the regular element itself. -/
theorem commute_of_mem_ambientCommutant_fixedSubalgebra (hR : R.IsConnectedRealPoints)
    {g : G} (hg : R.IsRegular g) {a : A} (ha : a ∈ R.ambientCommutant (R.fixedSubalgebra g)) :
    Commute (R.toUnits g : A) a := by
  let h := R.fixedSubalgebra g
  let T := R.jointCommutator (R.toUnits g : A)
  suffices hk : ker T = R.ambientCommutant h by
    have he := LinearMap.mem_ker.mp (hk.symm ▸ ha : a ∈ ker T)
    change R.jointCommutator (R.toUnits g : A) a = 0 at he
    rw [R.jointCommutator_apply, Prod.mk_eq_zero] at he
    exact sub_eq_zero.mp he.2
  have hh : R.IsCartanSubalgebra h := R.isCartanSubalgebra_fixedSubalgebra_of_isRegular hR hg
  obtain ⟨X₀, hX₀⟩ := R.cartanRegularElements_nonempty hh
  have hele := R.ker_jointCommutator_le_ambientCommutant hR hg
  by_contra hne
  have hlt : finrank ℝ (ker T) < finrank ℝ (R.ambientCommutant h) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hele hne)
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨W, hW⟩ := (LinearMap.range T).exists_isCompl
  let proj := (LinearMap.range T).projectionOnto W hW
  let F (x : A) := proj.comp ((R.jointCommutator x).comp s)
  let p (x : A) := (F x).det
  have hp := R.det_mem_polynomialFunctions proj s
  have hzero : p (R.toUnits g) = 0 :=
    R.polynomial_eq_zero_of_eventually_exp_smul_near hR hp X₀ (by
      filter_upwards [R.eventually_exists_conjSubalgebra_eq_engel
        (connectedRealPointsInnerType A G R hR) hh hX₀] with X hX
      obtain ⟨k, hk⟩ := hX.2
      filter_upwards [R.ambientCommutant_le_ker_jointCommutator_exp_smul hX.1] with t ht
      let x : A := R.toUnits (R.exp (t • X))
      let U := R.jointCommutator x
      have hdim : finrank ℝ (R.ambientCommutant (LieSubalgebra.engel ℝ X)) ≤
          finrank ℝ (ker U) := Submodule.finrank_mono ht
      rw [← hk, R.finrank_ambientCommutant_conj] at hdim
      have hd : finrank ℝ (LinearMap.range U) < finrank ℝ (LinearMap.range T) := by
        have hU := U.finrank_range_add_finrank_ker
        have hT := T.finrank_range_add_finrank_ker
        omega
      change (F x).det = 0
      by_contra hn
      have hinj : Function.Injective (F x) := LinearMap.ker_eq_bot.mp
        (of_not_not fun hker => hn (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker))
      have hsurj := LinearMap.injective_iff_surjective.mp hinj
      have hproj : Function.Surjective (proj.comp (LinearMap.range U).subtype) := by
        intro y
        obtain ⟨z, hz⟩ := hsurj y
        exact ⟨⟨U (s z), mem_range_self U (s z)⟩, hz⟩
      exact (not_le_of_gt hd) (LinearMap.finrank_le_finrank_of_surjective hproj)) g
  have hid : F (R.toUnits g) = LinearMap.id := by
    apply LinearMap.ext
    intro y
    have he : T (s y) = (y : E) := congrArg Subtype.val (DFunLike.congr_fun hs y)
    change proj (T (s y)) = y
    rw [he]
    exact Submodule.projectionOnto_apply_left hW y
  exact one_ne_zero (by simpa only [p, hid, LinearMap.det_id] using hzero)

end Langlands.RealReductive.RealReductiveGroup
