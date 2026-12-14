import Langlands.BaseChange.Unitary.SimilitudeUniformizerDiagonal
import Langlands.BaseChange.Unitary.SimilitudeElementaryDensity
import Langlands.BaseChange.Unitary.SimilitudeChartTorus
import Langlands.BaseChange.Unitary.SimilitudeRootSigns

/-! # Regular elementary parameters representing torus cosets -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open PrincipalSeries GeneralLinear

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)
  {T : TorusCoordinates C.principalSeriesBorel} {R : RootData T}

/-- The order criterion for the open positive chamber in matrix coordinates. -/
theorem regular_iff_strictAnti (h2 : IsUnit (2 : S))
    (hR : C.HasMatrixRootData T R (MonoidHom.id C.T) none) (t : C.T) :
    IsRegularTorusPoint R t ↔ ∀ w, StrictAnti (C.diagonalOrd t w) := by
  classical
  let _ : Fintype C.unitary.W := Fintype.ofFinite _
  have he (w : C.unitary.W) (i j : Fin n) :
      C.entryWeight T (MonoidHom.id C.T) (w,i,j) (T.valuation t).toAdd =
        C.diagonalOrd t w i - C.diagonalOrd t w j := by
    rw [C.diagonalOrd_atUniformizer T t w i, C.diagonalOrd_atUniformizer T t w j]
    rfl
  constructor
  · intro ht w i j hij
    obtain ⟨_, _, hentry, _⟩ := hR
    obtain ⟨k, hk⟩ := hentry (w,i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij,
      fun _ h => by cases h⟩)
    have hp : 0 < R.root k (T.valuation t).toAdd := ht k
    rcases hk with hk | ⟨_, _, hk⟩
    · rw [hk, he] at hp
      exact sub_pos.mp hp
    rw [hk _, he] at hp
    omega
  intro ht k
  obtain ⟨⟨w,i,j⟩, hpos, hk⟩ := (C.fullMatrixChart h2).exists_entry_root T R hR k
  change 0 < R.root k (T.valuation t).toAdd
  rw [hk]
  exact (he w i j).symm ▸ sub_pos.mpr (ht w hpos.1)

/-- The regular representative has singleton Levi blocks. -/
noncomputable def regularParameter (π : Sˣ) (t : C.T) (ht : ∀ w, StrictAnti (C.diagonalOrd t w)) :
    C.PositiveElementaryParameter π where
  t := C.powerDiagonal π t
  weight := C.diagonalOrd t
  positive w := (ht w).antitone
  diagonal := C.powerDiagonal_apply π t
  shape := C.borelShape
  weight_eq_iff w i j := by
    have hb (a : Fin n) : (BlockShape.singletons n).coordinateBlock a = a := by
      have h : (BlockShape.singletons n).index a (0 : Fin 1) = a := BlockShape.singletons_index a 0
      exact (congrArg (BlockShape.singletons n).coordinateBlock h).symm.trans
        ((BlockShape.singletons n).coordinateBlock_index_eq a (0 : Fin 1))
    change _ ↔ (BlockShape.singletons n).coordinateBlock i = (BlockShape.singletons n).coordinateBlock j
    rw [hb, hb, (ht w).injective.eq_iff]

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem isPowerDiagonal_mul {π : Sˣ} {s t : C.T}
    (hs : C.IsPowerDiagonal π s) (ht : C.IsPowerDiagonal π t) : C.IsPowerDiagonal π (s * t) := by
  intro w i
  obtain ⟨a, ha⟩ := hs w i
  obtain ⟨b, hb⟩ := ht w i
  refine ⟨a + b, ?_⟩
  rw [C.linearMatrix_mul_apply_diag, Pi.mul_apply, ha, hb, zpow_add, Units.val_mul, map_mul, Pi.mul_apply]

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

omit [NeZero n] in
private theorem scalarPower_extend (π : Fˣ) (k : ℤ) :
    D.upper.scalar (((Units.map (algebraMap F D.extension.L) π) ^ k : D.extension.Lˣ) : D.extension.L) =
      D.coefficientExtend (D.base.scalar ((π ^ k : Fˣ) : F)) := by
  rw [← map_zpow, D.coefficientExtend_scalar]
  rfl

theorem isPowerDiagonal_action {π : Fˣ} {t : D.upper.T}
    (ht : D.upper.IsPowerDiagonal (Units.map (algebraMap F D.extension.L) π) t) :
    D.upper.IsPowerDiagonal (Units.map (algebraMap F D.extension.L) π)
      (D.cyclicBorelAction.torusAutomorphism t) := by
  intro w i
  obtain ⟨z, g, hg⟩ := LocalFieldRingHom.exists_eq_comp_eval
    ((Pi.evalRingHom D.upper.unitary.B w).comp D.coefficientAction.toRingHom)
  have he (x : D.upper.M) : D.coefficientAction x w = g (x z) := hg x
  obtain ⟨k, hk⟩ := ht z i
  refine ⟨k, ?_⟩
  change D.coefficientAction (D.upper.linearMatrix t.val i i) w = _
  rw [he, hk, ← he, D.scalarPower_extend, D.coefficientAction_extend]

theorem isPowerDiagonal_torusNorm {π : Fˣ} {t : D.upper.T}
    (ht : D.upper.IsPowerDiagonal (Units.map (algebraMap F D.extension.L) π) t) :
    D.base.IsPowerDiagonal π (D.torusNorm t) := by
  let σ : MulAut D.upper.T := D.cyclicBorelAction.torusAutomorphism
  let P := D.upper.IsPowerDiagonal (Units.map (algebraMap F D.extension.L) π)
  have hp (k : ℕ) : P ((σ ^ k) t) := by
    induction k with
    | zero => exact ht
    | succ k ih => rw [pow_succ', MulAut.mul_apply]; exact D.isPowerDiagonal_action ih
  have hn (k : ℕ) : P (orderedNorm σ k t) := by
    induction k with
    | zero =>
      intro w i
      refine ⟨0, ?_⟩
      change (D.upper.toPi 1 w).val i i = _
      rw [map_one, Pi.one_apply, Units.val_one, Matrix.one_apply_eq, zpow_zero, Units.val_one,
        map_one, Pi.one_apply]
    | succ k ih => rw [orderedNorm_succ]; exact D.upper.isPowerDiagonal_mul ih (hp k)
  have he : (orderedNorm σ D.degree t).val = D.baseChange (D.torusNorm t).val := by
    rw [D.baseChange_torusNorm]
    exact orderedNorm_hom D.upper.T.subtype σ D.action (fun _ => rfl) D.degree t
  intro v i
  obtain ⟨w, rfl⟩ := D.componentSource_surjective v
  obtain ⟨k, hk⟩ := hn D.degree w i
  rw [he, D.scalarPower_extend] at hk
  change D.coefficientExtend (D.base.linearMatrix (D.torusNorm t).val i i) w = _ at hk
  rw [D.coefficientExtend_apply, D.coefficientExtend_apply] at hk
  exact ⟨k, (D.componentExtend w).injective hk⟩

theorem torusNorm_powerDiagonal {π : Fˣ} (hπ : (LocalFieldData.ofInstances F).ord (π : F) = 1)
    (t : D.upper.T) :
    D.torusNorm (D.upper.powerDiagonal (Units.map (algebraMap F D.extension.L) π) t) =
      D.base.powerDiagonal π (D.torusNorm t) := by
  obtain ⟨hb, hu⟩ := D.commonUniformizers hπ
  exact D.base.powerDiagonal_unique hb
    (D.isPowerDiagonal_torusNorm (fun w i => ⟨_, D.upper.powerDiagonal_apply _ t w i⟩))
    (D.diagonalOrd_torusNorm_eq (D.upper.diagonalOrd_powerDiagonal hu t))

variable {T₀ : TorusCoordinates D.base.principalSeriesBorel} {R₀ : RootData T₀}
  {T : TorusCoordinates D.upper.principalSeriesBorel} {R : RootData T}

/-- Every jointly regular pair occurs up to the two compact torus levels. -/
theorem exists_regularParameter
    (hR₀ : D.base.HasMatrixRootData T₀ R₀ (MonoidHom.id D.base.T) none)
    (hR : D.upper.HasMatrixRootData T R (MonoidHom.id D.upper.T) none)
    (t : D.upper.T) (ht : IsRegularTorusPoint R t)
    (hn : IsRegularTorusPoint R₀ (D.torusNorm t)) :
    ∃ p : SimilitudeElementaryParameter D, p.IsRegular ∧
      SameTorusCoset D.base.principalSeriesBorel (D.torusNorm t) p.base.t ∧
      SameTorusCoset D.upper.principalSeriesBorel t p.upper.t := by
  obtain ⟨x, hx, hx1⟩ := (LocalFieldData.ofInstances F).ord_surjective_nonzero 1
  let π := Units.mk0 x hx
  have hπ : (LocalFieldData.ofInstances F).ord (π : F) = 1 := hx1
  obtain ⟨hb, hu⟩ := D.commonUniformizers hπ
  have h2 := (two_ne_zero (α := F)).isUnit
  have h2' : IsUnit (2 : D.extension.L) := by
    have h := h2.map (algebraMap F D.extension.L)
    rwa [map_ofNat] at h
  have h₀ := (D.base.regular_iff_strictAnti h2 hR₀ _).mp hn
  have h := (D.upper.regular_iff_strictAnti h2' hR _).mp ht
  refine ⟨⟨π, hπ, D.base.regularParameter π _ h₀, D.upper.regularParameter _ _ h, ?_, fun _ => rfl⟩,
    h₀, D.base.sameTorusCoset_powerDiagonal hb _, D.upper.sameTorusCoset_powerDiagonal hu _⟩
  exact (D.baseChange_torusNorm _).symm.trans
    (congrArg (fun y : D.base.T => D.baseChange y.val) (D.torusNorm_powerDiagonal hπ t))

open SimilitudeModel in
/-- The contracting diagonal over the ground field gives a jointly regular shift. -/
theorem exists_jointlyRegular
    (hR₀ : D.base.HasMatrixRootData T₀ R₀ (MonoidHom.id D.base.T) none)
    (hR : D.upper.HasMatrixRootData T R (MonoidHom.id D.upper.T) none) :
    ∃ t : D.upper.T, IsRegularTorusPoint R t ∧ IsRegularTorusPoint R₀ (D.torusNorm t) := by
  obtain ⟨x, hx, hx1⟩ := (LocalFieldData.ofInstances F).ord_surjective_nonzero 1
  let π := Units.mk0 x hx
  have hπ : (LocalFieldData.ofInstances F).ord (π : F) = 1 := hx1
  obtain ⟨hb, hu⟩ := D.commonUniformizers hπ
  let p := D.base.borelPositiveParameter π
  let t : D.upper.T := ⟨D.baseChange p.t.val, D.baseChange_mem_T p.t.property⟩
  have he (w : D.base.unitary.W) : StrictAnti (p.weight w) := by
    intro i j hij
    obtain ⟨m, hm, ha⟩ := exists_contractingExponent_sub hij
    change contractingExponent j < contractingExponent i
    omega
  have h2 := (two_ne_zero (α := F)).isUnit
  have h2' : IsUnit (2 : D.extension.L) := by
    have h := h2.map (algebraMap F D.extension.L)
    rwa [map_ofNat] at h
  refine ⟨t, (D.upper.regular_iff_strictAnti h2' hR _).mpr ?_, ?_⟩
  · intro w
    have hw : D.upper.diagonalOrd t w = p.weight (D.componentSource w) := by
      funext i
      change (D.upper.unitary.localData w).ord (D.coefficientExtend (D.base.linearMatrix p.t.val i i) w) = _
      rw [D.coefficientExtend_apply, p.diagonal, ← D.coefficientExtend_apply, ← D.scalarPower_extend,
        D.upper.ord_scalar_power hu]
    rw [hw]
    exact he _
  have hp : IsRegularTorusPoint R₀ p.t := by
    apply (D.base.regular_iff_strictAnti h2 hR₀ _).mpr
    intro w
    have hw : D.base.diagonalOrd p.t w = p.weight w := by
      funext i
      change (D.base.unitary.localData w).ord (D.base.linearMatrix p.t.val i i w) = _
      rw [p.diagonal, D.base.ord_scalar_power hb]
    rw [hw]
    exact he _
  have hn : D.torusNorm t = p.t ^ D.degree := by
    apply Subtype.ext
    apply D.baseChange_injective
    rw [D.baseChange_torusNorm, Subgroup.coe_pow, map_pow]
    have hfix (k : ℕ) : (D.action ^ k) t.val = t.val := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', MulAut.mul_apply, ih]; exact D.action_baseChange _
    change orderedNorm D.action D.degree t.val = t.val ^ D.degree
    induction D.degree with
    | zero => simp
    | succ k ih => rw [orderedNorm_succ, ih, hfix, pow_succ]
  rw [hn]
  intro i
  change 0 < R₀.root i (T₀.valuation ((show D.base.principalSeriesBorel.borel.M from p.t) ^ D.degree)).toAdd
  rw [map_pow, toAdd_pow, map_nsmul, nsmul_eq_mul]
  exact mul_pos (by exact_mod_cast D.cyclic.pos) (hp i)

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
