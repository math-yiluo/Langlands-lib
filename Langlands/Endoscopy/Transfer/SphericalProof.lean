import Langlands.Endoscopy.Transfer.Spherical
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryAction
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-! # Proof of the spherical test identities

The unit of a mass-one Hecke corner is the indicator of the level subgroup. The twisted
right source action is evaluation at the inverse twist, multiplied by the inverse character.
The auxiliary unit is defined by its values on products of the central image with `L`, and
both auxiliary actions are convolutions against it. -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Filter
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Endoscopy.Transfer.Spherical
open Langlands.GroupScheme SimultaneousTransfer HarmonicAnalysis Hecke
open Langlands.AlgebraicGeometry.PointTopology
open scoped SimultaneousTransfer.PointInstances
universe u

section
variable {X : Type u} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]

private theorem locally_of_right (L : OpenSubgroup X) (f : X → ℂ)
    (hf : ∀ x k, k ∈ L → f (x * k) = f x) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  have ht : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    have hc : Continuous (fun y : X => x⁻¹ * y) := continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using hc.tendsto x
  filter_upwards [ht (L.isOpen.mem_nhds L.one_mem)] with y hy
  simpa using hf x (x⁻¹ * y) hy

variable [MeasurableSpace X] [BorelSpace X] [T2Space X]

private theorem one_apply (L : OpenSubgroup X) (hL : IsCompact (L : Set X))
    («μ» : Measure X) [«μ».IsHaarMeasure] (mass : «μ».real L = 1) (x : X) :
    (1 : HeckeAlgebra.Corner «μ» L hL) x = Set.indicator (L : Set X) (fun _ => (1 : ℂ)) x := by
  rw [← HeckeAlgebra.Corner.doubleCoset_one L hL «μ»,
    HeckeAlgebra.Corner.doubleCoset_apply_of_mass_one L hL «μ» mass, TestFunction.doubleCosetSet_one]

omit [IsTopologicalGroup X] [T2Space X] in
private theorem integral_level (L : OpenSubgroup X) («μ» : Measure X) (mass : «μ».real L = 1)
    (f : X → ℂ) (c : ℂ) (onL : ∀ x ∈ L, f x = c) (offL : ∀ x ∉ L, f x = 0) :
    ∫ x, f x ∂«μ» = c := by
  have eq : f = Set.indicator (L : Set X) (fun _ => c) := by
    funext x
    by_cases h : x ∈ L
    · rw [Set.indicator_of_mem h, onL x h]
    · rw [Set.indicator_of_notMem h, offL x h]
  rw [eq, integral_indicator_const c L.isOpen.measurableSet, mass, one_smul]
end

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  {D : Source α} {S : Stable E}

omit [LocallyOfFiniteType G.X.hom] in
private def iso (α : G ≅ G) : rationalPoints G ≃ₜ* rationalPoints G where
  toMulEquiv := rationalPoints.mapEquiv α
  continuous_toFun := continuous_rationalPointMap F α.hom.hom.hom
  continuous_invFun := continuous_rationalPointMap F α.inv.hom.hom

namespace SourceLevel
variable (U : SourceLevel D)

private def rightTest : U.algebra →ₗ[ℂ] SchwartzBruhat (rationalPoints G) where
  toFun h := ⟨fun y => ((D.ω ((iso α).symm y))⁻¹ : ℂˣ).val * h ((iso α).symm y), by
    constructor
    · apply locally_of_right U.K
      intro y k hk
      have hm : (iso α).symm k ∈ U.K := (U.preserves _).mp (by
        change iso α ((iso α).symm k) ∈ U.K
        simpa)
      rw [map_mul, map_mul, U.trivial _ hm, mul_one,
        show h ((iso α).symm y * (iso α).symm k) = h ((iso α).symm y) from
          HeckeAlgebra.Corner.rightInvariant _ _ _ h ⟨_, hm⟩ _]
    · exact ((SchwartzBruhat.hasCompactSupport (U.test h)).comp_homeomorph
        (iso α).symm.toHomeomorph).mul_left⟩
  map_add' h k := by
    apply Subtype.ext
    funext y
    exact mul_add _ (h ((iso α).symm y)) (k ((iso α).symm y))
  map_smul' z h := by
    apply Subtype.ext
    funext y
    exact mul_left_comm _ z (h ((iso α).symm y))

private theorem rightFormula : U.RightAction U.rightTest := by
  intro h y
  let z := (iso α).symm y
  have hz : rationalPoints.mapEquiv α z = y := (iso α).apply_symm_apply y
  have := U.right
  rw [← integral_mul_right_eq_self («μ» := D.dg) (fun x =>
    (1 : U.algebra) (y * (rationalPoints.mapEquiv α x)⁻¹) *
      (((D.ω x)⁻¹ : ℂˣ).val * h x)) z]
  symm
  apply integral_level U.K D.dg U.mass
  · intro x hx
    have ha : (rationalPoints.mapEquiv α x)⁻¹ ∈ U.K := U.K.inv_mem ((U.preserves _).mpr hx)
    rw [map_mul, hz, mul_inv_rev, mul_inv_cancel_left, one_apply _ _ _ U.mass,
      Set.indicator_of_mem ha, one_mul, map_mul, U.trivial x hx, one_mul,
      show h (x * z) = h z from HeckeAlgebra.Corner.leftInvariant _ _ _ h ⟨x, hx⟩ z]
    rfl
  · intro x hx
    have ha : (rationalPoints.mapEquiv α x)⁻¹ ∉ U.K := fun h =>
      hx ((U.preserves _).mp (by simpa using U.K.inv_mem h))
    rw [map_mul, hz, mul_inv_rev, mul_inv_cancel_left, one_apply _ _ _ U.mass,
      Set.indicator_of_notMem ha, zero_mul]

private theorem rightUnique {R} (hr : U.RightAction R) : R = U.rightTest := by
  apply LinearMap.ext
  intro h
  apply Subtype.ext
  funext y
  exact (hr h y).trans (U.rightFormula h y).symm

private theorem rightOne : U.rightTest 1 = U.test 1 := by
  apply Subtype.ext
  funext y
  let z := (iso α).symm y
  change ((D.ω z)⁻¹ : ℂˣ).val * (1 : U.algebra) z = (1 : U.algebra) y
  have hm : y ∈ U.K ↔ z ∈ U.K := by
    have hh : iso α z ∈ U.K ↔ z ∈ U.K := U.preserves z
    rwa [(iso α).apply_symm_apply y] at hh
  rw [one_apply _ _ _ U.mass, one_apply _ _ _ U.mass]
  by_cases h : z ∈ U.K
  · rw [U.trivial _ h, Set.indicator_of_mem h, Set.indicator_of_mem (hm.mpr h)]
    simp
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hm.mp h), mul_zero]

end SourceLevel

namespace AuxiliaryLevel
variable (V : AuxiliaryLevel S)

private def rule (f : rationalPoints J → ℂ) : Prop :=
  (∀ c z, z ∈ V.L → f (E.includeCenter c * z) = ((S.χ c)⁻¹ : ℂˣ).val) ∧
    ∀ y, f y ≠ 0 → ∃ c, ∃ z ∈ V.L, E.includeCenter c * z = y

omit [LocallyOfFiniteType J.X.hom] in
private theorem existsRule : ∃ f, V.rule f := by
  classical
  let P (y : rationalPoints J) := ∃ c, ∃ z ∈ V.L, E.includeCenter c * z = y
  let f (y : rationalPoints J) := if h : P y then ((S.χ h.choose)⁻¹ : ℂˣ).val else 0
  refine ⟨f, ?_, ?_⟩
  · intro c z hz
    have h : P (E.includeCenter c * z) := ⟨c, z, hz, rfl⟩
    obtain ⟨w, hw, eq⟩ := h.choose_spec
    have hm : E.includeCenter (h.choose⁻¹ * c) ∈ V.L := by
      have he : E.includeCenter (h.choose⁻¹ * c) = w * z⁻¹ := by
        rw [map_mul, map_inv, eq_mul_inv_iff_mul_eq, mul_assoc, inv_mul_eq_iff_eq_mul]
        exact eq.symm
      rw [he]
      exact V.L.mul_mem hw (V.L.inv_mem hz)
    have he := V.trivial _ hm
    rw [map_mul, map_inv, inv_mul_eq_one] at he
    simp only [f, dite_eq_left h, he]
  · intro y hy
    by_contra hn
    exact hy (dite_eq_right hn)

omit [LocallyOfFiniteType J.X.hom] in
private theorem rule_ext {f g : rationalPoints J → ℂ} (hf : V.rule f) (hg : V.rule g) :
    f = g := by
  funext y
  by_cases h : ∃ c, ∃ z ∈ V.L, E.includeCenter c * z = y
  · obtain ⟨c, z, hz, rfl⟩ := h
    exact (hf.1 c z hz).trans (hg.1 c z hz).symm
  · exact (not_ne_iff.mp (mt (hf.2 y) h)).trans (not_ne_iff.mp (mt (hg.2 y) h)).symm

omit [LocallyOfFiniteType J.X.hom] in
private theorem bi {f : rationalPoints J → ℂ} (hf : V.rule f) (x k : rationalPoints J)
    (hk : k ∈ V.L) : f (x * k) = f x ∧ f (k * x) = f x := by
  have right : V.rule (fun y => f (y * k)) := by
    constructor
    · intro c z hz
      dsimp only
      rw [mul_assoc]
      exact hf.1 _ _ (V.L.mul_mem hz hk)
    · intro y hy
      obtain ⟨c, z, hz, e⟩ := hf.2 _ hy
      exact ⟨c, z * k⁻¹, V.L.mul_mem hz (V.L.inv_mem hk),
        by rw [← mul_assoc, e, mul_inv_cancel_right]⟩
  have left : V.rule (fun y => f (k * y)) := by
    constructor
    · intro c z hz
      dsimp only
      rw [← mul_assoc, Subgroup.mem_center_iff.mp (E.central.map_mem_center c) k, mul_assoc]
      exact hf.1 _ _ (V.L.mul_mem hk hz)
    · intro y hy
      obtain ⟨c, z, hz, e⟩ := hf.2 _ hy
      refine ⟨c, k⁻¹ * z, V.L.mul_mem (V.L.inv_mem hk) hz, ?_⟩
      rw [← mul_assoc, ← Subgroup.mem_center_iff.mp (E.central.map_mem_center c) k⁻¹,
        mul_assoc, e, inv_mul_cancel_left]
  exact ⟨congrFun (V.rule_ext right hf) x, congrFun (V.rule_ext left hf) x⟩

omit [LocallyOfFiniteType J.X.hom] in
private theorem ruleOfUnit {f : E.testSpace S.χ} (hf : V.IsUnit f) : V.rule f.val := by
  refine ⟨fun c z hz => ?_, hf.2⟩
  rw [f.property.2.1 c z, hf.1 z hz, mul_one]

private theorem unitExists : ∃! g, V.IsUnit g := by
  obtain ⟨f, hf⟩ := V.existsRule
  have central (c y) : f (E.includeCenter c * y) = ((S.χ c)⁻¹ : ℂˣ).val * f y := by
    by_cases h : f y = 0
    · rw [h, mul_zero]
      by_contra hn
      obtain ⟨d, z, hz, eq⟩ := hf.2 _ hn
      have e : y = E.includeCenter (c⁻¹ * d) * z := by
        rw [map_mul, map_inv, mul_assoc, eq, inv_mul_cancel_left]
      rw [e, hf.1 _ z hz] at h
      exact Units.ne_zero _ h
    · obtain ⟨d, z, hz, rfl⟩ := hf.2 _ h
      rw [← mul_assoc, ← map_mul, hf.1 _ z hz, hf.1 _ z hz, map_mul, mul_inv_rev,
        Units.val_mul, mul_comm]
  have mem : f ∈ E.testSpace S.χ := by
    refine ⟨locally_of_right V.L f (fun x k hk => (V.bi hf x k hk).1), central,
      E.project '' (V.L : Set (rationalPoints J)), V.compact.image E.continuous_project, ?_⟩
    intro y hy
    obtain ⟨c, z, hz, rfl⟩ := hf.2 y hy
    have he : E.project (E.includeCenter c) = 1 := by
      apply MonoidHom.mem_ker.mp
      rw [S.action.kernel]
      exact ⟨c, rfl⟩
    exact ⟨z, hz, by rw [map_mul, he, one_mul]⟩
  refine ⟨⟨f, mem⟩, ⟨fun y hy => ?_, hf.2⟩, fun g hg => Subtype.ext
    (V.rule_ext (V.ruleOfUnit hg) hf)⟩
  simpa using hf.1 1 y hy

variable (a : rationalPoints J ≃ₜ* rationalPoints J) (f : E.testSpace S.χ)

private theorem integrable (h : V.algebra) (y : rationalPoints J) :
    Integrable (fun x => h x * f.val ((a x)⁻¹ * y)) V.dj := by
  let t := (HeckeAlgebra.Corner.toBiInvariant V.dj V.L V.compact h).val
  exact (SchwartzBruhat.continuous t |>.mul
    (f.property.1.continuous.comp (a.continuous.inv.mul continuous_const))).integrable_of_hasCompactSupport
      (SchwartzBruhat.hasCompactSupport t).mul_right

private def conv (hf : V.IsUnit f) : V.algebra →ₗ[ℂ] E.testSpace S.χ where
  toFun h := ⟨fun y => ∫ x, h x * f.val ((a x)⁻¹ * y) ∂V.dj, by
    refine ⟨locally_of_right V.L _ ?_, ?_, ?_⟩
    · intro y k hk
      apply integral_congr_ae
      filter_upwards with x
      rw [← mul_assoc, (V.bi (V.ruleOfUnit hf) _ k hk).1]
    · intro c y
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [← mul_assoc, Subgroup.mem_center_iff.mp (E.central.map_mem_center c) (a x)⁻¹,
        mul_assoc, f.property.2.1, mul_left_comm]
    · obtain ⟨K, hK, supp⟩ := f.property.2.2
      let t := (HeckeAlgebra.Corner.toBiInvariant V.dj V.L V.compact h).val
      have ht := (TestFunction.isCompact_support t).image (E.continuous_project.comp a.continuous)
      refine ⟨_, (ht.prod hK).image (continuous_fst.mul continuous_snd), ?_⟩
      intro y hy
      by_contra hn
      apply hy
      apply integral_eq_zero_of_ae
      filter_upwards with x
      change h x * f.val ((a x)⁻¹ * y) = 0
      by_cases hx : h x = 0
      · rw [hx, zero_mul]
      have hz : f.val ((a x)⁻¹ * y) = 0 := by
        by_contra he
        apply hn
        refine ⟨(E.project (a x), E.project ((a x)⁻¹ * y)), ⟨⟨x, hx, rfl⟩, supp _ he⟩, ?_⟩
        exact (map_mul E.project (a x) ((a x)⁻¹ * y)).symm.trans
          (congrArg E.project (mul_inv_cancel_left (a x) y))
      rw [hz, mul_zero]⟩
  map_add' h k := by
    apply Subtype.ext
    funext y
    change (∫ x, (h x + k x) * f.val ((a x)⁻¹ * y) ∂V.dj) = _
    simp only [add_mul]
    exact integral_add (V.integrable a f h y) (V.integrable a f k y)
  map_smul' z h := by
    apply Subtype.ext
    funext y
    change (∫ x, z * h x * f.val ((a x)⁻¹ * y) ∂V.dj) = _
    simp only [mul_assoc]
    exact integral_const_mul _ _

private theorem convOne (hf : V.IsUnit f) (ha : ∀ k, a k ∈ V.L ↔ k ∈ V.L) :
    V.conv a f hf 1 = f := by
  apply Subtype.ext
  funext y
  change (∫ x, (1 : V.algebra) x * f.val ((a x)⁻¹ * y) ∂V.dj) = f.val y
  apply integral_level V.L V.dj V.mass
  · intro x hx
    rw [one_apply _ _ _ V.mass, Set.indicator_of_mem hx, one_mul]
    exact (V.bi (V.ruleOfUnit hf) y _ (V.L.inv_mem ((ha _).mpr hx))).2
  · intro x hx
    rw [one_apply _ _ _ V.mass, Set.indicator_of_notMem hx, zero_mul]

private theorem map_eq (ha : ∀ k, a k ∈ V.L ↔ k ∈ V.L) : V.dj.map a = V.dj := by
  have hp : a ⁻¹' (V.L : Set (rationalPoints J)) = V.L := Set.ext ha
  have hm : V.dj V.L = 1 := by
    have h := congrArg ENNReal.ofReal V.mass
    rwa [ofReal_measureReal V.compact.measure_ne_top, ENNReal.ofReal_one] at h
  have hs := mulEquivHaarChar_smul_preimage V.dj (X := (V.L : Set (rationalPoints J))) a
  rw [hp, hm, ENNReal.smul_def, smul_eq_mul, mul_one] at hs
  have he : mulEquivHaarChar a = 1 := ENNReal.coe_eq_one.mp hs
  simpa only [he, one_smul] using mulEquivHaarChar_smul_map V.dj a

private theorem invariant (hf : V.IsUnit f) (ha : ∀ k, a k ∈ V.L ↔ k ∈ V.L)
    (h : V.algebra) (hh : ∀ x, h (a x) = h x) :
    V.conv (ContinuousMulEquiv.refl _) f hf h = V.conv a f hf h := by
  apply Subtype.ext
  funext y
  let b (x : rationalPoints J) := h x * f.val (x⁻¹ * y)
  have hb : Continuous b :=
    (SchwartzBruhat.continuous
      (HeckeAlgebra.Corner.toBiInvariant V.dj V.L V.compact h).val).mul
      (f.property.1.continuous.comp (continuous_id.inv.mul continuous_const))
  change (∫ x, b x ∂V.dj) = ∫ x, h x * f.val ((a x)⁻¹ * y) ∂V.dj
  have eq := integral_map (φ := a) (f := b) a.continuous.aemeasurable hb.aestronglyMeasurable
    («μ» := V.dj)
  rw [V.map_eq a ha] at eq
  refine eq.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (· * f.val ((a x)⁻¹ * y)) (hh x)

private theorem conjInvariant (h : V.algebra) (x g : rationalPoints J)
    (hg : ∃ c, ∃ k ∈ V.L, E.includeCenter c * k = g * x⁻¹) :
    h (g * x * g⁻¹) = h x := by
  obtain ⟨c, k, hk, eq⟩ := hg
  have e : g * x * g⁻¹ = k * x * k⁻¹ := by
    calc
      _ = (g * x⁻¹) * x * (g * x⁻¹)⁻¹ := by group
      _ = _ := by
        rw [← eq, mul_inv_rev, mul_assoc _ k x, mul_assoc _ _ (k⁻¹ * _),
          ← mul_assoc (k * x), ← Subgroup.mem_center_iff.mp (E.central.map_mem_center c),
          inv_mul_cancel_right]
  rw [e]
  exact (HeckeAlgebra.Corner.rightInvariant _ _ _ h ⟨_, V.L.inv_mem hk⟩ (k * x)).trans
    (HeckeAlgebra.Corner.leftInvariant _ _ _ h ⟨_, hk⟩ x)

private theorem switched (hf : V.IsUnit f) (ha : ∀ k, a k ∈ V.L ↔ k ∈ V.L)
    (fix : ∀ c, a (E.includeCenter c) = E.includeCenter c) (h : V.algebra)
    (y : rationalPoints J) :
    (V.conv a f hf h).val y = ∫ x, f.val (y * (a x)⁻¹) * h x ∂V.dj := by
  let g := a.symm y
  have ag : a g = y := a.apply_symm_apply y
  have := V.right
  let b (x : rationalPoints J) := h x * f.val ((a x)⁻¹ * y)
  change (∫ x, b x ∂V.dj) = _
  rw [← integral_mul_left_eq_self b g,
    ← integral_mul_right_eq_self (fun x => b (g * x)) g⁻¹]
  apply integral_congr_ae
  filter_upwards with x
  have e : (a (g * (x * g⁻¹)))⁻¹ * y = y * (a x)⁻¹ := by
    rw [map_mul, map_mul, map_inv, ag]
    group
  dsimp only [b]
  rw [e, mul_comm (f.val _)]
  by_cases hz : f.val (y * (a x)⁻¹) = 0
  · rw [hz, mul_zero, mul_zero]
  obtain ⟨c, k, hk, eq⟩ := hf.2 _ hz
  rw [← mul_assoc g, V.conjInvariant h x g]
  refine ⟨c, a.symm k, (ha _).mp (by simpa), ?_⟩
  apply a.injective
  rw [map_mul, fix, a.apply_symm_apply, eq, map_mul, ag, map_inv]

private def actions (hf : V.IsUnit f) : Actions V where
  unit := f
  isUnit := hf
  left := V.conv (ContinuousMulEquiv.refl _) f hf
  right := V.conv (iso φ) f hf
  left_apply := fun _ _ => rfl
  right_apply := V.switched (iso φ) f hf V.preserves V.fixes

private theorem unique : Subsingleton (Actions V) := by
  constructor
  rintro ⟨g, hg, l, r, hl, hr⟩ ⟨k, hk, l', r', hl', hr'⟩
  have e := V.unitExists.unique hg hk
  subst k
  have el : l = l' := LinearMap.ext fun h =>
    Subtype.ext (funext fun y => (hl h y).trans (hl' h y).symm)
  have er : r = r' := LinearMap.ext fun h =>
    Subtype.ext (funext fun y => (hr h y).trans (hr' h y).symm)
  subst l'
  subst r'
  rfl

end AuxiliaryLevel

/-- The character-twisted source action and the two actions on the auxiliary unit. -/
theorem sphericalTests : SphericalTestsStatement.{u} := by
  constructor
  · intro F _ _ _ _ _ G _ _ α D U
    refine ⟨one_apply U.K U.compact D.dg U.mass, ?_,
      ⟨U.rightTest, U.rightFormula, fun _ => U.rightUnique⟩, ?_⟩
    · intro h y
      exact congrArg (fun t : U.algebra => U.test t y) (mul_one h).symm
    · intro r hr
      rw [U.rightUnique hr]
      exact ⟨U.rightOne, fun _ _ => rfl⟩
  · intro F _ _ _ _ _ H J _ _ _ _ θ φ E S V
    obtain ⟨f, hf⟩ := V.unitExists.exists
    refine ⟨V.unitExists, ⟨V.actions f hf⟩, V.unique, fun A => ?_⟩
    rw [V.unique.allEq A (V.actions f hf)]
    exact ⟨V.convOne (ContinuousMulEquiv.refl _) f hf (fun _ => Iff.rfl),
      V.convOne (iso φ) f hf V.preserves, V.invariant (iso φ) f hf V.preserves⟩

end Langlands.Endoscopy.Transfer.Spherical
