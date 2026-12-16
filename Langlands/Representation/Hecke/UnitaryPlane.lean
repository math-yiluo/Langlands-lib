import Mathlib.Analysis.Normed.Ring.Lemmas
import Langlands.Representation.Hecke.UnitaryCongruence
import Langlands.BruhatTits.SpecialCompact.SmallSubgroupPredicates
import Langlands.BruhatTits.SpecialCompact.ContractionPredicates
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Integral and triangular subgroups in unitary matrix coordinates -/

namespace Langlands.Hecke.UnitaryCongruence.Plane

open Topology IsUltrametricDist BruhatTits.SpecialCompact

variable {E H : Type*} [NontriviallyNormedField E] [IsUltrametricDist E] [Group H]
  [TopologicalSpace H] {P : Plane E H} {D U L : Subgroup H}

local notation "r" => ‖(2 : E)‖

/-- Matrix realization of the group and its three standard subgroups. -/
structure Realized (P : Plane E H) (D U L : Subgroup H) : Prop where
  embedding : IsEmbedding P.M
  range : ∀ m, m ∈ Set.range P.M ↔
    m * !![P.σ (m 1 1), P.σ (m 0 1); P.σ (m 1 0), P.σ (m 0 0)] = 1
  diag : ∀ g, g ∈ D ↔ P.M g 0 1 = 0 ∧ P.M g 1 0 = 0
  upper : ∀ g, g ∈ U ↔ ∃ x, P.M g = !![1, x; 0, 1]
  lower : ∀ g, g ∈ L ↔ ∃ x, P.M g = !![1, 0; x, 1]

namespace Realized

variable (R : P.Realized D U L)
include R

omit [IsUltrametricDist E] in
theorem closedEmbedding : IsClosedEmbedding P.M := by
  refine ⟨R.embedding, ?_⟩
  let adj := fun m : Matrix (Fin 2) (Fin 2) E =>
    !![P.σ (m 1 1), P.σ (m 0 1); P.σ (m 1 0), P.σ (m 0 0)]
  have hs : Continuous P.σ := Isometry.continuous (Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, P.iso])
  have ha : Continuous adj := by
    apply continuous_matrix
    intro j k
    fin_cases j <;> fin_cases k <;> simp [adj] <;> exact hs.comp (continuous_apply_apply _ _)
  rw [show Set.range P.M = {m | m * adj m = 1} from Set.ext R.range]
  exact isClosed_eq (continuous_id.matrix_mul ha) continuous_const

theorem compact_integral [ProperSpace E] : IsCompact (P.integral : Set H) := by
  have hc : IsCompact {x : E | ‖x‖ ≤ 1} := by
    simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : E) 1
  exact R.closedEmbedding.isCompact_preimage hc.matrix

omit R [Group H] in
private theorem open_bound {f : H → E} (hf : Continuous f) {s : ℝ} (hs : 0 < s) :
    IsOpen {g | ‖f g‖ ≤ s} := by
  simpa only [Metric.closedBall, dist_zero_right, Set.preimage_ofPred_eq] using
    (isOpen_closedBall (0 : E) hs.ne').preimage hf

theorem open_level : IsOpen (P.level : Set H) := by
  have he := R.embedding.continuous.matrix_elem
  have hs := pow_pos P.two_pos 2
  have hr (j k) : IsOpen {g | P.Root (P.M g j k)} :=
    (open_bound (he j k) hs).union (open_bound ((he j k).sub continuous_const) hs)
  have h := (open_bound ((he 0 0).sub (continuous_const (y := 1))) P.two_pos).inter
    ((open_bound ((he 1 1).sub (continuous_const (y := 1))) P.two_pos).inter
      ((open_bound ((he 0 0).sub (he 1 1)) hs).inter ((hr 0 1).inter (hr 1 0))))
  refine (congrArg IsOpen ?_).mp h
  ext g
  exact ⟨fun ⟨a,d,e,b,c⟩ => ⟨a,d,e,b,c⟩, fun h : P.Level g => ⟨h.a,h.d,h.diff,h.b,h.c⟩⟩

/-- The level subgroup with its open topology condition. -/
def openLevel (R : P.Realized D U L) : OpenSubgroup H := ⟨P.level, R.open_level⟩

theorem compact_level [ProperSpace E] [IsTopologicalGroup H] : IsCompact (P.level : Set H) :=
  R.compact_integral.of_isClosed_subset (P.level.isClosed_of_isOpen R.open_level) P.level_le_integral

omit [IsUltrametricDist E] in
theorem unipotents {x : E} (hx : P.σ x = -x) :
    (∃ u : H, P.M u = !![1, x; 0, 1]) ∧ (∃ l : H, P.M l = !![1, 0; x, 1]) := by
  constructor <;> apply (R.range _).mpr <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx]

omit R [TopologicalSpace H] in
theorem level_upper {u : H} {x : E} (hu : P.M u = !![1, x; 0, 1]) : u ∈ P.level ↔ P.Root x := by
  change P.Level _ ↔ _
  refine ⟨fun h => by simpa [hu] using h.b, fun h => ?_⟩
  constructor <;> simp [hu, Root]
  exact h

omit R [TopologicalSpace H] in
theorem level_lower {l : H} {x : E} (hl : P.M l = !![1, 0; x, 1]) : l ∈ P.level ↔ P.Root x := by
  change P.Level _ ↔ _
  refine ⟨fun h => by simpa [hl] using h.c, fun h => ?_⟩
  constructor <;> simp [hl, Root]
  exact h

private theorem quotients {l d u : H} (hl : l ∈ L) (hd : d ∈ P.level ⊓ D)
    (hu : u ∈ U) :
    P.M l = !![1, 0; P.M (l*d*u) 1 0 / P.M (l*d*u) 0 0, 1] ∧
    P.M u = !![1, P.M (l*d*u) 0 1 / P.M (l*d*u) 0 0; 0, 1] := by
  obtain ⟨x,hx⟩ := (R.lower _).mp hl
  obtain ⟨y,hy⟩ := (R.upper _).mp hu
  have ⟨h01,h10⟩ := (R.diag _).mp hd.2
  have ha := P.norm_eq_one (show P.Level d from hd.1).a
  have hn : P.M d 0 0 ≠ 0 := norm_ne_zero_iff.mp (ha ▸ one_ne_zero)
  simp [map_mul, hx, hy, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h01, h10, hn]

private theorem factors {g : H} (hg : g ∈ P.level) :
    ∃ l ∈ P.level ⊓ L, ∃ d ∈ P.level ⊓ D, ∃ u ∈ P.level ⊓ U, l * d * u = g := by
  have h01 := congrArg (fun m => m 0 1) (P.mul_inv g)
  have h10 := congrArg (fun m => m 1 0) (P.inv_mul g)
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  have hb := P.skew_ratio (x := P.M g 0 1) (y := P.M g 0 0) ((add_comm _ _).trans h01)
  have hc := P.skew_ratio (x := P.M g 1 0) (y := P.M g 0 0) (by
    rw [mul_comm, mul_comm (P.M g 0 0), add_comm]; exact h10)
  obtain ⟨l,hl⟩ := (R.unipotents hc).2
  obtain ⟨u,hu⟩ := (R.unipotents hb).1
  have hk : P.Level g := hg
  have hkl := (level_lower hl).mpr (hk.c.div hk.a)
  have hku := (level_upper hu).mpr (hk.b.div hk.a)
  have ha := P.norm_eq_one hk.a
  have hn : P.M g 0 0 ≠ 0 := norm_ne_zero_iff.mp (ha ▸ one_ne_zero)
  refine ⟨l, ⟨hkl,(R.lower _).mpr ⟨_,hl⟩⟩, l⁻¹ * g * u⁻¹, ⟨P.level.mul_mem
    (P.level.mul_mem (P.level.inv_mem hkl) hg) (P.level.inv_mem hku), (R.diag _).mpr ?_⟩,
    u, ⟨hku, (R.upper _).mpr ⟨_,hu⟩⟩, by simp [mul_assoc]⟩
  simp [map_mul, P.inv, hl, hu, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hb, hc, hn]
  field_simp
  ring

theorem iwahori : HasIwahoriIntersectionDecomposition P.level D U L := by
  constructor
  · intro a b hab
    have h : (a.1 : H) * a.2.1 * a.2.2 = (b.1 : H) * b.2.1 * b.2.2 :=
      congrArg (fun x : P.level => (x : H)) hab
    have ha := R.quotients a.1.property.2 a.2.1.property a.2.2.property.2
    have hb := R.quotients b.1.property.2 b.2.1.property b.2.2.property.2
    rw [h] at ha
    have hl := R.embedding.injective (ha.1.trans hb.1.symm)
    have hu := R.embedding.injective (ha.2.trans hb.2.symm)
    rw [hl, hu] at h
    exact Prod.ext (Subtype.ext hl) (Prod.ext (Subtype.ext (mul_left_cancel (mul_right_cancel h)))
      (Subtype.ext hu))
  · intro g
    obtain ⟨l,hl,d,hd,u,hu,h⟩ := R.factors g.property
    exact ⟨(⟨l,hl⟩, ⟨d,hd⟩, ⟨u,hu⟩), Subtype.ext h⟩

omit R [TopologicalSpace H] in
theorem split_scale {t x : E} (ht : P.σ t = t) (hn : ‖t‖ ≤ 1) (hx : P.Root x) :
    P.Root (t * t * x) := by
  rcases hn.eq_or_lt with h | h
  · exact hx.scale (by simpa only [ht] using P.unit_bound t h)
  have hs := P.skew_bound (t * P.i) (by rw [map_mul, ht, P.skew, mul_neg])
    (by rwa [norm_mul, P.norm_i, mul_one])
  rw [norm_mul, P.norm_i, mul_one, sq] at hs
  exact .inl (sq_le (by rwa [norm_mul]) hx.bound)

theorem weak {S : Set H} (hs : ∀ m ∈ S, ∃ t : E,
    P.σ t = t ∧ ‖t‖ ≤ 1 ∧ t ≠ 0 ∧ P.M m = !![t,0;0,t⁻¹]) :
    WeakChamberContraction P.level U L S := by
  intro m hm
  obtain ⟨t,ht,hn,ht0,he⟩ := hs m hm
  constructor
  · rintro _ ⟨g,hg,rfl⟩
    obtain ⟨x,hx⟩ := (R.upper _).mp hg.2
    have h : P.M (m * g * m⁻¹) = !![1,t * t * x; 0,1] := by
      rw [map_mul, map_mul, P.inv, hx, he]
      ext j k
      fin_cases j <;> fin_cases k <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ht, ht0]
      ring
    exact ⟨(level_upper h).mpr (split_scale ht hn ((level_upper hx).mp hg.1)),
      (R.upper _).mpr ⟨_, h⟩⟩
  · rintro _ ⟨g,hg,rfl⟩
    obtain ⟨x,hx⟩ := (R.lower _).mp hg.2
    have h : P.M (m⁻¹ * g * m⁻¹⁻¹) = !![1,0;t * t * x,1] := by
      rw [inv_inv, map_mul, map_mul, P.inv, hx, he]
      ext j k
      fin_cases j <;> fin_cases k <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ht, ht0]
      ring
    exact ⟨(level_lower h).mpr (split_scale ht hn ((level_lower hx).mp hg.1)),
      (R.lower _).mpr ⟨_, h⟩⟩

omit [IsUltrametricDist E] in
/-- A lower factor that turns the upper unit unipotent into a Weyl
representative has parameter of norm one. -/
theorem opposite_unit {u v w : H} (hu : P.M u = !![1,P.i;0,1]) (hv : v ∈ L) (hw : w ∈ L)
    (hconj : (v*u*w)⁻¹ * u * (v*u*w) ∈ L) :
    ∃ x : E, ‖x‖ = 1 ∧ P.M v = !![1,0;x,1] := by
  obtain ⟨x,hx⟩ := (R.lower v).mp hv
  obtain ⟨y,hy⟩ := (R.lower w).mp hw
  obtain ⟨z,hz⟩ := (R.lower _).mp hconj
  let m := v*u*w
  have he : u * m = m * (m⁻¹ * u * m) := by simp [← mul_assoc]
  have he' := congrArg (fun a => P.M a 0 1) he
  change P.M (m⁻¹ * u * m) = _ at hz
  rw [map_mul, map_mul P.M m, hz] at he'
  simp [m, map_mul, hx, hy, hu, Matrix.mul_apply, Fin.sum_univ_two] at he'
  have hi : P.i ≠ 0 := norm_ne_zero_iff.mp (P.norm_i ▸ one_ne_zero)
  have h := eq_neg_of_add_eq_zero_left (he'.resolve_left hi)
  refine ⟨x, ?_, hx⟩
  simpa only [norm_mul, norm_neg, norm_one, P.norm_i, mul_one] using congrArg norm h

omit [IsUltrametricDist E] in
private theorem max_le_one {K : Subgroup H} (hc : IsCompact (K : Set H))
    (j k : Fin 2) (h : ∀ g ∈ K, ∃ g' ∈ K, ‖P.M g' j k‖ = ‖P.M g j k‖ ^ 2) :
    ∀ g ∈ K, ‖P.M g j k‖ ≤ 1 := by
  obtain ⟨g,hg,hmax⟩ := hc.exists_isMaxOn ⟨1,K.one_mem⟩
    (R.embedding.continuous.matrix_elem j k).norm.continuousOn
  obtain ⟨g',hg',he⟩ := h g hg
  have hle := hmax hg'
  change ‖P.M g' j k‖ ≤ ‖P.M g j k‖ at hle
  rw [he, sq] at hle
  intro v hv
  apply le_trans (hmax hv)
  by_contra! hgt
  exact (lt_mul_self hgt).not_ge hle

/-- A maximal compact containing the two unit unipotents is exactly the
integral subgroup. -/
theorem eq_integral [ProperSpace E] {K : Subgroup H}
    (hK : Maximal (fun K : Subgroup H => IsCompact (K : Set H)) K)
    {u v : H} (hu : u ∈ K) (hv : v ∈ K) (he : P.M u = !![1,P.i;0,1])
    {x : E} (hx : ‖x‖ = 1) (hf : P.M v = !![1,0;x,1]) : K = P.integral := by
  have upper (g : H) : ‖P.M (g * v * g⁻¹) 0 1‖ = ‖P.M g 0 1‖ ^ 2 ∧
      ‖P.M (g * v * g⁻¹) 1 0‖ = ‖P.M g 1 1‖ ^ 2 := by
    have e (j k : Fin 2) (h : j ≠ k) :
        P.M (g * v * g⁻¹) j k = P.M g j 1 * x * P.M g⁻¹ 0 k := by
      have e' := congrArg (fun a => P.M a j k) (mul_inv_cancel g)
      simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two, map_one, Matrix.one_apply_ne h] at e'
      rw [map_mul, map_mul, hf]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination e'
    rw [e 0 1 (by decide), e 1 0 (by decide), P.inv]
    simp [norm_mul, hx, P.iso, sq]
  have lower (g : H) : ‖P.M (g * u * g⁻¹) 1 0‖ = ‖P.M g 1 0‖ ^ 2 ∧
      ‖P.M (g * u * g⁻¹) 0 1‖ = ‖P.M g 0 0‖ ^ 2 := by
    have e (j k : Fin 2) (h : j ≠ k) :
        P.M (g * u * g⁻¹) j k = P.M g j 0 * P.i * P.M g⁻¹ 1 k := by
      have e' := congrArg (fun a => P.M a j k) (mul_inv_cancel g)
      simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two, map_one, Matrix.one_apply_ne h] at e'
      rw [map_mul, map_mul, he]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination e'
    rw [e 1 0 (by decide), e 0 1 (by decide), P.inv]
    simp [norm_mul, P.norm_i, P.iso, sq]
  have hv' {g : H} (hg : g ∈ K) := K.mul_mem (K.mul_mem hg hv) (K.inv_mem hg)
  have hu' {g : H} (hg : g ∈ K) := K.mul_mem (K.mul_mem hg hu) (K.inv_mem hg)
  have hb := R.max_le_one hK.1 0 1 fun g hg => ⟨_, hv' hg, (upper g).1⟩
  have hc := R.max_le_one hK.1 1 0 fun g hg => ⟨_, hu' hg, (lower g).1⟩
  have le_of_sq_le_one {a : ℝ} (h : a ^ 2 ≤ 1) : a ≤ 1 := by
    by_contra! hgt
    rw [sq] at h
    exact (hgt.trans (lt_mul_self hgt)).not_ge h
  have sub : K ≤ P.integral := by
    intro g hg j k
    fin_cases j <;> fin_cases k
    · exact le_of_sq_le_one ((lower g).2.symm.le.trans (hb _ (hu' hg)))
    · exact hb g hg
    · exact hc g hg
    · exact le_of_sq_le_one ((upper g).2.symm.le.trans (hc _ (hv' hg)))
  exact le_antisymm sub (hK.2 R.compact_integral sub)

open scoped Pointwise

omit R [TopologicalSpace H] in
private theorem lower_bound {a b w : E} (ha : ‖a‖ = 1) (hb : P.Root b)
    (hw : r < ‖w * P.σ w‖) (hw' : ‖w * P.σ w‖ < 1) :
    r * ‖w * P.σ w‖ ≤ ‖a * (2 * P.i) * (w * P.σ w) + b‖ := by
  have he : ‖a * (2 * P.i) * (w * P.σ w)‖ = r * ‖w * P.σ w‖ := by
    rw [norm_mul, norm_mul, norm_mul, ha, P.norm_i, one_mul, mul_one]
  have hn : ‖a * (2 * P.i) * (w * P.σ w)‖ ≠ ‖b‖ := by
    rw [he]
    rcases hb with h | h
    · exact ((h.trans_lt (by rw [sq]; exact mul_lt_mul_of_pos_left hw P.two_pos))).ne'
    · intro eq
      have hb' : ‖b‖ < r := eq ▸ mul_lt_of_lt_one_right P.two_pos hw'
      have h' : ‖b - (b - 2 * P.i)‖ < r := (sub_le (le_max_left _ _) (le_max_right _ _)).trans_lt
        (max_lt hb' (h.trans_lt (by rw [sq]; exact mul_lt_of_lt_one_right P.two_pos P.two_lt)))
      rw [sub_sub_cancel, norm_mul, P.norm_i, mul_one] at h'
      exact h'.false
  rw [norm_add_eq_max_of_norm_ne_norm hn, he]
  exact le_max_left _ _

/-- A ramified diagonal followed by a level unipotent and a sufficiently deep
split diagonal leaves every left level translate of a fixed bounded tail. -/
theorem escape {C S : Set H} (hC : ∀ c ∈ C, P.M c 0 1 = 0 ∧ ‖P.M c 0 0‖ ≤ 1)
    {w π : E} (hw : r < ‖w * P.σ w‖) (hw' : ‖w * P.σ w‖ < 1)
    (hp : ∃ f ∈ S, P.M f = !![w,0;0,(P.σ w)⁻¹])
    (hπ : π ≠ 0) (hπ' : ‖π‖ < 1)
    (hq : ∀ j : ℕ, ∃ q ∈ S, P.M q = !![π^j,0;0,(π^j)⁻¹]) (T : Set H) (hT : IsCompact T) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ n ∈ P.level, p * n * q ∉ (P.level : Set H) * C * T := by
  obtain ⟨B,hB⟩ := hT.bddAbove_image (R.embedding.continuous.matrix_elem 0 1).norm.continuousOn
  have hlim : Filter.Tendsto (fun j : ℕ => B * ‖P.σ w‖ * ‖π‖ ^ j) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hπ').const_mul
      (B * ‖P.σ w‖)
  obtain ⟨j,hj⟩ := (hlim.eventually (gt_mem_nhds (mul_pos P.two_pos (P.two_pos.trans hw)))).exists
  obtain ⟨p,hpS,hep⟩ := hp
  obtain ⟨q,hqS,heq⟩ := hq j
  obtain ⟨n,hen⟩ := (R.unipotents (x := 2 * P.i) (by rw [map_mul, map_ofNat, P.skew, mul_neg])).1
  have hn : n ∈ P.level := (level_upper hen).mpr (.inr (by simp))
  refine ⟨p,hpS,q,hqS,n,hn,?_⟩
  rintro ⟨_,⟨k,hk,c,hc,rfl⟩,t,ht,he⟩
  have hke : k⁻¹ * p * n * q = c * t := by
    rw [mul_assoc, mul_assoc, ← mul_assoc p, ← he, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
  have hct : ‖P.M (c * t) 0 1‖ ≤ B := by
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (hC c hc).1, zero_mul, add_zero]
    exact left_le (hC c hc).2 (hB ⟨t,ht,rfl⟩)
  have hσ : P.σ w ≠ 0 := right_ne_zero_of_mul (norm_ne_zero_iff.mp (P.two_pos.trans hw).ne')
  have hentry : P.M (c * t) 0 1 * P.σ w * π^j =
      P.M k⁻¹ 0 0 * (2 * P.i) * (w * P.σ w) + P.M k⁻¹ 0 1 := by
    rw [← hke, map_mul, map_mul, map_mul, hep, hen, heq]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_one, add_zero, zero_add]
    field_simp
  have hk' : P.Level k⁻¹ := P.level.inv_mem hk
  have hlow := lower_bound (P.norm_eq_one hk'.a) hk'.b hw hw'
  rw [← hentry] at hlow
  refine hj.not_ge (hlow.trans ?_)
  rw [← norm_pow]
  exact prod_le (prod_le hct le_rfl) le_rfl

end Realized
end Langlands.Hecke.UnitaryCongruence.Plane
