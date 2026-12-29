import Langlands.Endoscopy.LieTrace.OrbitalHowe
import Langlands.HarmonicAnalysis.UnitConjugation.OrderLevels
import Langlands.Endoscopy.LieTrace.AdjointSliceProof
import Langlands.Endoscopy.LieTrace.SliceLevelsProof
import Langlands.Endoscopy.LieTrace.Sl2DilationProof
import Langlands.Endoscopy.LieTrace.NormalSliceProof
import Langlands.Endoscopy.LieTrace.NullTripleProof
import Langlands.Endoscopy.LieTrace.SliceDescentProof
import Langlands.Endoscopy.LieTrace.OrbitalEscapeProof

/-! # Howe finiteness by descent in the adjoint rank and scale -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel Filter Set Module LieAlgebra
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
  _root_.Topology
universe u v

namespace Howe

def additive {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    {V : Type v} [AddCommGroup V] [Module F V] [TopologicalSpace V] [IsModuleTopology F V] [ContinuousAdd V] [ContinuousSMul F V]
    (e : V ≃ₗ[F] V) : V ≃ₜ+ V where
  toAddEquiv := e.toAddEquiv
  continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

def complexity (x : Space G) : ℕ := by
  classical
  exact if NullDirection G x then finrank F (Space G) - finrank F (ad F (Space G) x).range + 1
    else 0

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
private lemma null_of_pos {x : Space G} (h : 0 < complexity G x) : NullDirection G x := by
  by_contra hn
  simp [complexity, hn] at h

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private lemma complexity_drop {x y : Space G} (hx : NullDirection G x)
    (h : finrank F (ad F (Space G) x).range < finrank F (ad F (Space G) y).range) :
    complexity G y < complexity G x := by
  have := Submodule.finrank_le (ad F (Space G) y).range
  unfold complexity
  rw [ite_eq_left hx]
  split <;> omega

lemma open_lower (z : Space G) (hz : 0 < complexity G z) :
    IsOpen {w | w ≠ 0 ∧ complexity G w < complexity G z} := by
  have : T2Space (Space G) := t2Space_of_finiteDimensional F (Space G)
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : T1Space (Space G) := T2Space.t1Space
  have hn := null_of_pos G hz
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, h⟩
  refine inter_mem (isOpen_ne.mem_nhds hx) ?_
  by_cases hnx : NullDirection G x
  · obtain ⟨W, hW⟩ := (ad F (Space G) x).range.exists_isCompl
    filter_upwards [eventually_adjointRange_compl hW] with y hy
    change complexity G y < _
    apply complexity_drop G hn
    simp only [complexity, ite_eq_left hn, ite_eq_left hnx] at h
    have := hy.1
    omega
  · unfold NullDirection at hnx
    push Not at hnx
    obtain ⟨p, hp, hi, hp0⟩ := hnx
    filter_upwards [(isClosed_eq hp (continuous_const (y := p 0))).isOpen_compl.mem_nhds hp0]
      with y hy
    have hny : ¬ NullDirection G y := fun H => hy (H p hp hi)
    change complexity G y < _
    simpa only [complexity, ite_eq_right hny] using hz

def symmetries : Set (Space G ≃ₜ+ Space G) :=
  {k | ∃ g : rationalPoints G, ∀ y, k y = g • y}

lemma has_action (g : rationalPoints G) :
    ∃ k ∈ symmetries G, ∀ y, k y = g • y :=
  ⟨additive (conjugation G g).toLinearEquiv, ⟨g, fun _ => rfl⟩, fun _ => rfl⟩

def shrink (t : Fˣ) (n : ℕ) : Space G ≃ₜ+ Space G :=
  additive (LinearEquiv.smulOfUnit (M := Space G) ((t ^ 2) ^ n))

omit [LocallyOfFiniteType G.X.hom] in
lemma shrink_apply (t : Fˣ) (n : ℕ) (x : Space G) :
    shrink G t n x = (t.val ^ 2) ^ n • x := by
  change (((t ^ 2) ^ n : Fˣ) : F) • x = _
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

lemma scales_tendsto {t : Fˣ} (ht : Tendsto (fun n : ℕ => t.val ^ n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (t.val ^ 2) ^ n) atTop (𝓝 0) := by
  simpa only [← pow_mul, mul_comm (2 : ℕ), zero_pow (by decide : 2 ≠ 0)] using ht.pow 2

variable [CharZero F]

/-- The inverse action contracts normal coordinates and preserves the tangent space. -/
private lemma dilate {h z f : Space G} (ht : IsSl2Triple h z f) (t : Fˣ)
    {W : Submodule F (Space G)} (b : Basis (Fin (finrank F W)) F W)
    (m : Fin (finrank F W) → ℕ)
    (hb : ∀ i, ⁅h, (b i : Space G)⁆ = (-(m i : F)) • (b i : Space G)) :
    ∃ g : Space G ≃ₗ[F] Space G, additive g ∈ symmetries G ∧ g z = t.val ^ 2 • z ∧
      (∀ x ∈ (ad F (Space G) z).range, g.symm x ∈ (ad F (Space G) z).range) ∧
      (∀ i, g.symm (b i : Space G) = t.val ^ m i • (b i : Space G)) ∧
      (∀ x ∈ W, g x ∈ W) := by
  obtain ⟨a, ha⟩ := sl2Dilation G ht t
  let e := conjugation G a
  have he : e z = t.val ^ 2 • z := by
    simpa only [Int.cast_ofNat, zpow_ofNat] using! ha z 2 (by
      rw [Int.cast_ofNat, ht.lie_h_e_smul F])
  have hbi (i) : e (b i : Space G) = (t.val ^ m i)⁻¹ • (b i : Space G) := by
    simpa only [zpow_neg, zpow_natCast] using! ha (b i) (-(m i : ℤ)) (by
      rw [Int.cast_neg, Int.cast_natCast, hb])
  refine ⟨e.toLinearEquiv, ⟨a, fun _ => rfl⟩, he, ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨(t.val ^ 2)⁻¹ • e.symm v, ?_⟩
    apply e.injective
    change e ⁅z, _⁆ = e (e.symm ⁅z, v⁆)
    rw [e.map_lie, he, map_smul, e.apply_symm_apply, e.apply_symm_apply, smul_lie,
      lie_smul, smul_inv_smul₀ (pow_ne_zero 2 t.ne_zero)]
  · intro i
    apply e.injective
    change e (e.symm _) = _
    rw [e.apply_symm_apply, map_smul]
    change _ = _ • e (b i)
    rw [hbi, smul_inv_smul₀ (pow_ne_zero _ t.ne_zero)]
  · intro x hx
    let v : W := ⟨x, hx⟩
    have hx' : x = ∑ i, b.repr v i • (b i : Space G) := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        (congrArg W.subtype (b.sum_repr v)).symm
    change e x ∈ W
    rw [hx', map_sum]
    refine W.sum_mem fun i _ => ?_
    rw [map_smul, hbi]
    exact W.smul_mem _ (W.smul_mem _ (b i).property)

/-- Strict rank growth on the affine slice gives a neighborhood of descent. -/
private lemma slice_lower (hG : IsConnectedReductive G) {z : Space G} (hz : z ≠ 0)
    (hn : NullDirection G z) {W : Submodule F (Space G)}
    (hr : ∀ᶠ w in 𝓝 (0 : Space G), w ∈ W → w ≠ 0 →
      (∃ h' f' : Space G, IsSl2Triple h' (z + w) f') →
        finrank F (ad F (Space G) z).range < finrank F (ad F (Space G) (z + w)).range) :
    ∀ᶠ w in 𝓝 (0 : Space G), w ∈ W → z + w = z ∨
      (z + w ≠ 0 ∧ complexity G (z + w) < complexity G z) := by
  have : T2Space (Space G) := t2Space_of_finiteDimensional F (Space G)
  have : T1Space (Space G) := T2Space.t1Space
  have hne : ∀ᶠ w in 𝓝 (0 : Space G), z + w ≠ 0 := by
    exact (((continuous_const (y := z)).add continuous_id).tendsto (0 : Space G)).eventually
      (show ∀ᶠ y in 𝓝 (z + 0), y ≠ 0 from isOpen_ne.mem_nhds (by simpa using hz))
  filter_upwards [hr, hne] with w hw hwz hwW
  by_cases hw0 : w = 0
  · exact Or.inl (by rw [hw0, add_zero])
  refine Or.inr ⟨hwz, ?_⟩
  by_cases h : NullDirection G (z + w)
  · exact complexity_drop G hn (hw hwW hw0 (nullTriple G hG _ hwz h))
  simp [complexity, h, hn]

/-- Only finitely many tangent vectors matter, even though the threshold in
scale for each vector is allowed to be different. -/
private lemma shift_patch (hs : LevelShiftStatement.{u}) (hG : IsConnectedReductive G)
    {t : Fˣ} (ht : Tendsto (fun n : ℕ => t.val ^ n) atTop (𝓝 0)) (z : Space G)
    (M E : CosetLevel (Space G)) (s : Finset (ad F (Space G) z).range)
    (hcover : ∀ x ∈ E.group, ∃ y ∈ s, (y : Space G) - x ∈ M.group) :
    ∃ U ∈ 𝓝 z, ∀ x ∈ E.group, ∀ᶠ n in atTop, ∀ y ∈ U, ∃ k,
      LevelSymmetry (symmetries G) M k ∧ ∃ m ∈ M.group,
        k y = y + shrink G t (n + 1) (x + m) := by
  choose U hU hshift using fun i : s =>
    hs G hG (symmetries G) (has_action G) z M i.val.val i.val.property
  refine ⟨⋂ i, U i, iInter_mem.mpr hU, fun x hx => ?_⟩
  obtain ⟨v, hv, hvm⟩ := hcover x hx
  let i : s := ⟨v, hv⟩
  filter_upwards [((scales_tendsto ht).comp (tendsto_add_atTop_nat 1)).eventually (hshift i)]
    with n hn y hy
  obtain ⟨k, hk, m, hm, he⟩ := hn y (mem_iInter.mp hy i)
  refine ⟨k, hk, v.val - x + m, M.group.add_mem hvm hm, ?_⟩
  rw [shrink_apply, show x + (v.val - x + m) = v.val + m by abel]
  exact he

/-- A compact patch can be taken small both before shifting and after dilation. -/
lemma make_slice (hs : LevelSliceStatement.{u}) (ht : LevelShiftStatement.{u})
    (hG : IsConnectedReductive G) {t : Fˣ} (hp : Tendsto (fun n : ℕ => t.val ^ n) atTop (𝓝 0))
    (z : Space G) (hz : z ≠ 0) (hpos : 0 < complexity G z) (L : CosetLevel (Space G)) :
    SliceAt (symmetries G) (shrink G t) (complexity G) z L := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : T1Space F := T2Space.t1Space
  have : T2Space (Space G) := t2Space_of_finiteDimensional F (Space G)
  have : LocallyCompactSpace (Space G) := locallyCompactSpace_of_finiteDimensional F (Space G)
  have hn := null_of_pos G hpos
  obtain ⟨h, f, htr⟩ := nullTriple G hG z hz hn
  obtain ⟨W, hW, ⟨b, m, hb⟩, hRank⟩ := normalSlice (k := F) htr
  obtain ⟨g, hg, hgz, hgT, hgb, hgW⟩ := dilate G htr t b m hb
  obtain ⟨M, E, E', s, hML, hME, hME', hEE', hcover⟩ :=
    sliceLevels t.val hp _ _ hW b m g hgT hgb L
  obtain ⟨U, hu, hshift⟩ := shift_patch G ht hG hp z M E s hcover
  let a := (t.val ^ 2)⁻¹
  have hsmall : ∀ᶠ w in 𝓝 (0 : Space G), z + w ∈ U ∧
      (a • g w ∈ W → z + a • g w = z ∨
        (z + a • g w ≠ 0 ∧ complexity G (z + a • g w) < complexity G z)) := by
    have h₁ : Tendsto (fun w => z + w) (𝓝 (0 : Space G)) (𝓝 z) := by
      have hc : Continuous (fun w : Space G => z + w) := (continuous_const (y := z)).add continuous_id
      simpa only [add_zero] using hc.tendsto 0
    have h₂ : Tendsto (fun w => a • g w) (𝓝 (0 : Space G)) (𝓝 0) := by
      have hc : Continuous (fun w => a • g w) :=
        (IsModuleTopology.continuous_of_linearMap g.toLinearMap).const_smul a
      simpa only [map_zero, smul_zero] using hc.tendsto 0
    exact (h₁.eventually (eventually_mem_set.mpr hu)).and
      (h₂.eventually (slice_lower G hG hz hn hRank))
  obtain ⟨K, hk, hK, hKc⟩ := LocallyCompactSpace.local_compact_nhds 0 _ hsmall
  have hcW : IsClosed (W : Set (Space G)) := by
    let P := (ad F (Space G) z).range.projection W hW
    have hker : LinearMap.ker P = W := Submodule.ker_projection hW
    rw [← hker]
    exact isClosed_eq (IsModuleTopology.continuous_of_linearMap P) continuous_const
  refine ⟨M, E, E', additive g, (fun w => z + w) '' ((W : Set (Space G)) ∩ K),
    hML, hME, hME', hg, hEE', (hKc.inter_left hcW).image (continuous_const.add continuous_id),
    hs G hG (symmetries G) (has_action G) z W hW M K hk, ?_, ?_⟩
  · intro x hx
    filter_upwards [hshift x hx] with n hns
    rintro _ ⟨w, ⟨_, hw⟩, rfl⟩
    exact hns _ (hK hw).1
  · rintro _ ⟨w, ⟨hwW, hw⟩, rfl⟩
    have he : (shrink G t 1).symm (additive g (z + w)) = z + a • g w := by
      apply (shrink G t 1).injective
      rw [ContinuousAddEquiv.apply_symm_apply, shrink_apply, pow_one]
      change g (z + w) = _
      rw [map_add, hgz, smul_add, smul_inv_smul₀ (pow_ne_zero 2 t.ne_zero)]
    rw [he]
    exact (hK hw).2 (W.smul_mem a (hgW _ hwW))

section Cosets
variable {V : Type v} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]

lemma coset_support (L : CosetLevel V) (x : V) :
    Function.support (latticeCosetTest L.group L.isOpen L.isCompact x).val ⊆
      (fun b => x + b) '' (L.group : Set V) := by
  intro y hy
  change latticeCosetTest L.group L.isOpen L.isCompact x y ≠ 0 at hy
  rw [latticeCosetTest_apply] at hy
  split at hy
  · rename_i he
    rw [eq_comm, QuotientAddGroup.mk'_eq_mk'] at he
    exact he
  · exact (hy rfl).elim

lemma coset_transport (k : V ≃ₜ+ V) (M N : CosetLevel V)
    (h : k '' (M.group : Set V) = N.group) (x y : V) :
    latticeCosetTest M.group M.isOpen M.isCompact x y =
    latticeCosetTest N.group N.isOpen N.isCompact (k x) (k y) := by
  have he : k y - k x ∈ N.group ↔ y - x ∈ M.group := by
    rw [← map_sub]
    change k _ ∈ (N.group : Set V) ↔ _
    rw [← h, k.injective.mem_set_image]
    rfl
  rw [latticeCosetTest_apply, latticeCosetTest_apply]
  have hq (L : AddSubgroup V) (u v : V) :
      QuotientAddGroup.mk' L u = QuotientAddGroup.mk' L v ↔ u - v ∈ L := by
    rw [← sub_eq_zero, ← map_sub]
    exact QuotientAddGroup.eq_zero_iff _
  by_cases hm : y - x ∈ M.group
  · rw [ite_eq_left ((hq M.group y x).mpr hm), ite_eq_left ((hq N.group (k y) (k x)).mpr (he.mpr hm))]
  · rw [ite_eq_right ((hq M.group y x).not.mpr hm),
      ite_eq_right ((hq N.group (k y) (k x)).not.mpr (he.not.mpr hm))]

end Cosets

open MeasureTheory MulAction QuotientIntegration

omit [CharZero F] in
private lemma invariant {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)
    {C : Set (Space G)} (D : C → Module.Dual ℂ (SchwartzBruhat (Space G)))
    (hD : ∀ y f, D y f = P.J y.val f) :
    letI := IsModuleTopology.isTopologicalAddGroup F (Space G)
    ∀ k ∈ symmetries G, ∀ M N : CosetLevel (Space G), k '' (M.group : Set (Space G)) = N.group →
      ∀ x, cosetValues D M x = cosetValues D N (k x) := by
  let := IsModuleTopology.isTopologicalAddGroup F (Space G)
  rintro k ⟨g, hg⟩ M N h x
  funext y
  let f := latticeCosetTest M.group M.isOpen M.isCompact x
  let f' := latticeCosetTest N.group N.isOpen N.isCompact (k x)
  change D y f = D y f'
  rw [hD, hD]
  unfold Kernel.J
  split
  · rename_i hy
    congr 1
    let H := stabilizer (rationalPoints G) y.val
    have he : ActionOrbital.orbitFunction (rationalPoints G) y.val f.val =
        ActionOrbital.orbitFunction (rationalPoints G) y.val f'.val ∘ rightTranslate H g⁻¹ := by
      funext q
      induction q using Quotient.inductionOn with
      | _ b =>
        change f (b⁻¹ • y.val) = f' ((b * g⁻¹)⁻¹ • y.val)
        rw [mul_inv_rev, inv_inv, mul_smul, ← hg]
        exact coset_transport k M N h x _
    unfold ActionOrbital.orbitalIntegral
    rw [he]
    exact ((P.measures y.val hy).compat.right_invariant g⁻¹).integral_comp
      (rightTranslate H g⁻¹).isOpenEmbedding.measurableEmbedding _
  · rfl

end Howe

open Howe

/-- Finiteness with the two local analytic statements as inputs. -/
theorem orbitalHoweOfAnalytic (hs : LevelSliceStatement.{u}) (ht : LevelShiftStatement.{u}) :
    OrbitalHoweStatement.{u} := by
  intro F _ _ _ _ _ G _ _ ψ P hG _ C hC D hD
  let := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have : LocallyCompactSpace (Space G) := locallyCompactSpace_of_finiteDimensional F (Space G)
  have : CompactOpenExhaustion (Space G) := compactOpenExhaustion_of_finiteDimensional F (Space G)
  obtain ⟨L, hLc, hLo, _⟩ := CompactOpenExhaustion.exists_superset {(0 : Space G)} isCompact_singleton
  obtain ⟨a, ha, ha1⟩ := Valuation.IsNontrivial.exists_lt_one (v := ValuativeRel.valuation F)
  let t := Units.mk0 a (by simpa using ha)
  have hp : Tendsto (fun n : ℕ => t.val ^ n) atTop (𝓝 0) :=
    UnitConjugation.tendsto_pow_atTop_nhds_zero_of_valuation_lt_one ha1
  have hsucc (n : ℕ) (x : Space G) : shrink G t (n + 1) x = shrink G t 1 (shrink G t n x) := by
    rw [shrink_apply, shrink_apply, shrink_apply, pow_one, pow_succ', smul_smul]
  have hzero (x : Space G) : Tendsto (fun n => shrink G t n x) atTop (𝓝 0) := by
    simpa only [shrink_apply, zero_smul] using (scales_tendsto hp).smul_const x
  refine cosetDescent D (shrink G t) (complexity G) ⟨⟨L, hLo, hLc⟩⟩
    (fun x => by rw [shrink_apply, pow_zero, one_smul]) hsucc hzero ?_
  refine sliceDescent D (symmetries G) _ _ hsucc hzero ?_ (invariant G P D hD) ?_
    (fun z _ => open_lower G z) (make_slice G hs ht hG hp)
  · rintro k ⟨g, hg⟩ n x
    rw [hg, hg, shrink_apply, shrink_apply]
    exact (map_smul (conjugation G g) _ x).symm
  · intro z _ hz M
    have hn : ¬ NullDirection G z := by
      intro h
      simp [complexity, h] at hz
    obtain ⟨U, hu, hsep⟩ := orbitalEscape G P C hC z hn M.group M.isCompact
    refine ⟨U, hu, ?_⟩
    filter_upwards [(scales_tendsto hp).eventually hsep] with n hns x hx
    funext y
    rw [shrink_apply] at hx
    change D y (latticeCosetTest M.group M.isOpen M.isCompact x) = 0
    rw [hD]
    exact hns x hx _ (coset_support M x) _ y.property

/-- Simultaneous finiteness on bounded families of regular orbits. -/
theorem orbitalHowe : OrbitalHoweStatement.{u} :=
  orbitalHoweOfAnalytic levelSlice levelShift

end Langlands.Endoscopy.LieTrace
