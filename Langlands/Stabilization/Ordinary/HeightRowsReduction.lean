import Langlands.Stabilization.Ordinary.HeightRows
import Langlands.Stabilization.Geometric.FrameHeights

/-! # Strongly regular rows and limits on the height domain -/

noncomputable section

open CategoryTheory Filter Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.ProjectedTransfer
open scoped Classical CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Ordinary.HeightRows

attribute [local instance] Component.pointTopology

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
    {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}

/-- Geometric conjugacy on the ordinary chart is conjugacy with respect to
any local frame on the same component. -/
private theorem conjugate_frame {k : Type} [Field k] [CharZero k] {M : MultipleGroup k}
    {i : M.Index} {x y : (M.component i).points}
    (h : geometricConjugate (Iso.refl (M.component i).G) x y) :
    M.GeometricallyConjugate (i := i) (j := i) x y := by
  let G := (M.component i).G
  let b := toAlgebraicClosure k
  let e := baseChangeBasePointsEquiv b G
  obtain ⟨w, hw⟩ := h
  change w⁻¹ * baseChangeBasePoint b G x *
    rationalPoints.map ((GroupScheme.baseChange b).map (𝟙 G)) w = baseChangeBasePoint b G y at hw
  simp only [(GroupScheme.baseChange b).map_id, rationalPoints.map_apply,
    Grp.id_hom_hom, Category.comp_id] at hw
  have he := congrArg e hw
  simp only [map_mul, map_inv, baseChangeBasePoint, e, MulEquiv.apply_symm_apply] at he
  intro f _
  have self (z : barSpec k ⟶ (M.component i).G.X) : (f.ψ i i).toFun (𝟙 _) z = z :=
    ((f.ψ i i).toFun (𝟙 _)).injective (f.comp i i i (𝟙 _) z).symm
  rw [self]
  exact isConj_iff.mpr ⟨(e w)⁻¹, by rw [inv_inv]; exact he⟩

section Height

variable (T : TransferSetup R ζ) (V : Finset (Place F)) (harch : ∀ w, Sum.inl w ∈ V)

include harch in
/-- Preserving each local height preserves the height condition on the tuple. -/
theorem tuple_domain_of_height (s t : ∀ v : V, (T.target v.val).Reg ())
    (hdomain : (TargetTuple.points T V (fun v => ⟨(), s v⟩)).2 ∈
      T.central.torus.domain V (TargetTuple.points T V (fun v => ⟨(), s v⟩)).1)
    (heq : ∀ v : V, T.aux.H.localHeight T.aux.index v.val (t v).val =
      T.aux.H.localHeight T.aux.index v.val (s v).val) :
    (TargetTuple.points T V (fun v => ⟨(), t v⟩)).2 ∈
      T.central.torus.domain V (TargetTuple.points T V (fun v => ⟨(), t v⟩)).1 := by
  change (fun v => (s v).val) ∈ T.central.torus.domain V (T.aux.H.indices V T.aux.index) at hdomain
  change (fun v => (t v).val) ∈ T.central.torus.domain V (T.aux.H.indices V T.aux.index)
  rw [T.central.torus.domain_indices harch] at hdomain ⊢
  change (∏ v : V, T.aux.H.localHeight T.aux.index v.val (t v).val) ∈
    T.central.torus.heightImage T.aux.index
  rw [Finset.prod_congr rfl (fun v _ => heq v)]
  exact hdomain

include harch in
/-- Every conjugate in the stable sum stays on the height domain. -/
theorem targetConj_domain (b : T.target.Target) (s r : ∀ v : V, (T.target v.val).Reg ())
    (hdomain : (TargetTuple.points T V (fun v => ⟨(), s v⟩)).2 ∈
      T.central.torus.domain V (TargetTuple.points T V (fun v => ⟨(), s v⟩)).1)
    (hr : ∀ v : V, r v ∈ ((b.atPlace v.val).R () (s v)).reps)
    (q : TargetCosets T V (fun v => ⟨(), r v⟩)) :
    (targetConj T V (fun v => ⟨(), r v⟩) q).2 ∈
      T.central.torus.domain V (T.aux.H.indices V T.aux.index) := by
  have heq (v : V) : T.aux.H.localHeight T.aux.index v.val (r v).val =
      T.aux.H.localHeight T.aux.index v.val (s v).val := by
    apply Multiplicative.toAdd.injective
    apply DFunLike.ext
    intro χ
    have hc := conjugate_frame (M := (T.aux.H.localGroup v.val).toMultipleGroup)
      (i := T.aux.localIndex v.val) (((b.atPlace v.val).R () (s v)).stable _ (hr v))
    rw [T.aux.H.height_character, T.aux.H.height_character,
      (T.aux.H.localization v.val).eval_match (i := T.aux.index) (j := T.aux.index)
        (χ := χ) .refl hc]
  have hr' := tuple_domain_of_height T V harch s r hdomain heq
  let g : T.aux.H.ComponentPoints V (T.aux.H.indices V T.aux.index) := fun v => (q v).out
  let x : T.aux.H.ComponentPoints V (T.aux.H.indices V T.aux.index) := fun v => (r v).val
  have eq : (targetConj T V (fun v => ⟨(), r v⟩) q).2 =
      g⁻¹ * x * g := by
    funext v
    change ((T.target v.val).ordinary ()).orbitFunction (r v).val id (q v) =
      ((q v).out)⁻¹ * (r v).val * (q v).out
    conv_lhs => rw [← Quotient.out_eq (q v)]
    rfl
  rw [eq]
  have := domain_normal T.central.torus V (T.aux.H.indices V T.aux.index)
  simpa only [inv_inv] using this.conj_mem x hr' g⁻¹

end Height

variable {T : TransferSetup R ζ} (D : TransferData T) (V : Finset (Place F))
    (harch : ∀ w, Sum.inl w ∈ V)

include harch in
/-- The strongly `G`-regular tuples admit rows even if they have no source image. -/
theorem exists_rowTarget (t : ∀ v : V, (T.target v.val).Reg ())
    (ht : ∀ v : V, T.regular v.val ⟨(), t v⟩) :
    ∃ j : Row D V, rowTarget D V j = (fun v => ⟨(), t v⟩) := by
  let j : Row D V := fun i => match i with
    | ⟨none, _⟩ => ⟨fun w => ⟨(), t ⟨.inl w, harch w⟩⟩, fun w => ht ⟨.inl w, harch w⟩⟩
    | ⟨some p, hp⟩ => ⟨⟨(), t ⟨.inr p, (some_mem_blocks V p).mp hp⟩⟩,
        ht ⟨.inr p, (some_mem_blocks V p).mp hp⟩⟩
  exact ⟨j, funext (by rintro ⟨w | p, h⟩ <;> rfl)⟩

theorem targetWeight_ne_zero (T : TransferSetup R ζ) (V : Finset (Place F)) (y : TargetTuple T V) :
    targetWeight T V y ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => Complex.ofReal_ne_zero.mpr
    ((T.target v.val).weight_pos _ _).ne'

/-- Strongly `G`-regular points can be chosen simultaneously along a sequence
preserving all the centralizers and local heights. -/
theorem exists_regular_seq (T : TransferSetup R ζ) (V : Finset (Place F)) (b : T.target.Target)
    (hd : ∀ v : V, TorusDensity T v.val) (s : ∀ v : V, (T.target v.val).Reg ()) :
    ∃ t : ℕ → ∀ v : V, (T.target v.val).Reg (),
      (∀ v : V, Tendsto (fun n => (t n v).val) atTop (𝓝 (s v).val)) ∧
      (∀ n v, T.regular v.val ⟨(), t n v⟩) ∧
      (∀ n v, (T.target v.val).stabilizer () (t n v) = (T.target v.val).stabilizer () (s v)) ∧
      ∀ n v, T.aux.H.localHeight T.aux.index v.val (t n v).val =
        T.aux.H.localHeight T.aux.index v.val (s v).val := by
  have localSeq (v : V) : ∃ u : ℕ → (T.target v.val).Reg (),
      (∀ n, u n ∈ regularOnTorus T v.val (s v) ∧
        T.aux.H.localHeight T.aux.index v.val (u n).val =
          T.aux.H.localHeight T.aux.index v.val (s v).val) ∧
      Tendsto u atTop (𝓝 (s v)) := by
    let := (b.atPlace v.val).measures.countable ()
    exact mem_closure_iff_seq_limit.mp (hd v (s v))
  choose u hu hlim using localSeq
  exact ⟨fun n v => u v n, fun v => (continuous_subtype_val.tendsto _).comp (hlim v),
    fun n v => (hu v n).1.1, fun n v => (hu v n).1.2, fun n v => (hu v n).2⟩

/-- Sequential convergence of the classical stable sums on fixed tori and
height fibres suffices for stable detection. -/
theorem stableDetection_of_tendsto (hd : ∀ v : V, TorusDensity T v.val) (g : T.target.At V)
    (hlim : ∀ (s : ∀ v : V, (T.target v.val).Reg ()) (t : ℕ → ∀ v : V, (T.target v.val).Reg ()),
      (∀ v : V, Tendsto (fun n => (t n v).val) atTop (𝓝 (s v).val)) →
      (∀ n v, (T.target v.val).stabilizer () (t n v) = (T.target v.val).stabilizer () (s v)) →
      (∀ n v, T.aux.H.localHeight T.aux.index v.val (t n v).val =
        T.aux.H.localHeight T.aux.index v.val (s v).val) →
      (TargetTuple.points T V (fun v => ⟨(), s v⟩)).2 ∈
        T.central.torus.domain V (TargetTuple.points T V (fun v => ⟨(), s v⟩)).1 →
      Tendsto (fun n => ∑ r ∈ targetReps T V D.stable (fun v => ⟨(), t n v⟩),
        targetClassical T V D.stable r (targetRealize T V harch g)) atTop
        (𝓝 (∑ r ∈ targetReps T V D.stable (fun v => ⟨(), s v⟩),
          targetClassical T V D.stable r (targetRealize T V harch g))))
    {tests : GeometricTests T.targetCharacter V} {B : DistributionBasis T.targetCharacter V tests}
    (N : B.RegularNormalization) (hN : StableNormalization T V D.stable N)
    {φ : tests.space} (hφ : φ.val = targetRealize T V harch g)
    (hg : ∀ j ∈ relevant D V,
      targetStable T V D.stable (rowTarget D V j) (targetRealize T V harch g) = 0) :
    φ ∈ B.stablyNull := by
  apply (N.null φ).mpr
  intro δ
  obtain ⟨a, c, y, hy, he⟩ := hN δ
  have hmem : y.points.2 ∈ T.central.torus.domain V y.points.1 := by
    rw [hy]
    exact ((N.lifts δ).point c).property
  let s : ∀ v : V, (T.target v.val).Reg () := fun v => (y v).2
  have ey : y = (fun v => ⟨(), s v⟩) := by
    funext v
    change y v = ⟨(), (y v).2⟩
    rcases y v with ⟨⟨⟩, r⟩
    rfl
  rw [ey] at hmem
  obtain ⟨t, ht, hr, hc, hh⟩ := exists_regular_seq T V D.stable hd s
  have eq : (∑ r ∈ targetReps T V D.stable (fun v => ⟨(), s v⟩),
      targetClassical T V D.stable r (targetRealize T V harch g)) = 0 := by
    apply tendsto_nhds_unique_of_forall (hlim s t ht hc hh hmem) tendsto_const_nhds
    intro n
    obtain ⟨j, hj⟩ := exists_rowTarget D V harch (t n) (hr n)
    have hm : j ∈ relevant D V := by
      change (rowTarget D V j).points.2 ∈ T.central.torus.domain V (rowTarget D V j).points.1
      rw [hj]
      exact tuple_domain_of_height T V harch s (t n) hmem (hh n)
    have hz := hg j hm
    rw [hj, targetStable] at hz
    exact (mul_eq_zero.mp hz).resolve_left (targetWeight_ne_zero T V _)
  rw [he φ (hφ.symm ▸ targetRealize_onTarget T V harch g), hφ, ey, targetStable, eq,
    mul_zero, mul_zero]

end Langlands.Stabilization.Ordinary.HeightRows
