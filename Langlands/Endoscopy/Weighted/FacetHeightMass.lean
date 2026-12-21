import Langlands.Endoscopy.Weighted.LocalVertices
import Langlands.Endoscopy.Weighted.RationalLie

/-! # Distribution of rational heights on a compact subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalParabolic

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj Pointwise

universe u r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G} (Q : LocalParabolic B i)

private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance tg : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance bs : BorelSpace (rationalPoints G) := ⟨rfl⟩
private local instance lc : LocallyCompactSpace (rationalPoints G) :=
  rationalPoint_locallyCompactSpace F G

local notation "Hgt" => rationalCharacters M →+ ℝ
local notation "dg" => RationalLie.groupHaar B

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Right multiplication by the base compact preserves the height. -/
theorem height_mul_of_mem_integralPoints (g : rationalPoints G) {x : rationalPoints G}
    (hx : x ∈ B.integralPoints) : Q.height (g * x) = Q.height g := by
  have hg : g ∈ Set.range (rationalPoints.map Q.p) *
      (B.integralPoints : Set (rationalPoints G)) := Q.covering.symm ▸ Set.mem_univ g
  obtain ⟨_, ⟨a, rfl⟩, b, hb, rfl⟩ := hg
  rw [Q.height_eq _ a (by rw [mul_assoc (rationalPoints.map Q.p a),
    inv_mul_cancel_left]; exact B.integralPoints.mul_mem hb hx),
    Q.height_eq _ a (by simpa using hb)]

theorem locallyConstant_height : IsLocallyConstant Q.height := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  have hg : g ∈ (fun x => g⁻¹ * x) ⁻¹' (B.integralPoints : Set (rationalPoints G)) := by
    simp
  filter_upwards [(B.isOpen_integralPoints_localField.preimage
    (continuous_const.mul continuous_id)).mem_nhds hg] with x hx
  simpa using Q.height_mul_of_mem_integralPoints g (x := g⁻¹ * x) hx

variable (K : Subgroup (rationalPoints G)) (n : rationalPoints G)

/-- Probability mass of one height of `n x` with `x` drawn from `K`. -/
def heightMass (H : Hgt) : ℝ :=
  (dg).real {x | x ∈ K ∧ Q.height (n * x) = H} / (dg).real K

/-- Joint probability of a specified height and a specified reduction. -/
def jointHeightMass {Z : Type r} [Group Z] (ρ : K →* Z) (H : Hgt) (z : Z) : ℝ :=
  (dg).real {x | ∃ hx : x ∈ K, Q.height (n * x) = H ∧ ρ ⟨x, hx⟩ = z} / (dg).real K

omit [IsAffineHom G.X.hom] in
theorem heightMass_nonneg (H : Hgt) : 0 ≤ Q.heightMass K n H :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem height_range_finite (hc : IsCompact (K : Set (rationalPoints G))) :
    (Set.range fun x : K => Q.height (n * x.val)).Finite := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  exact (Q.locallyConstant_height.comp_continuous
    (continuous_const.mul continuous_subtype_val)).range_finite

omit [IsAffineHom G.X.hom] in
theorem heightMass_zero (H : Hgt)
    (h : H ∉ Set.range fun x : K => Q.height (n * x.val)) :
    Q.heightMass K n H = 0 := by
  have he : {x | x ∈ K ∧ Q.height (n * x) = H} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨⟨x, hx.1⟩, hx.2⟩
  simp [heightMass, he]

theorem heightMass_marginal (ho : IsOpen (K : Set (rationalPoints G)))
    (hc : IsCompact (K : Set (rationalPoints G))) {Z : Type r} [Group Z] [Fintype Z]
    (ρ : K →* Z) (hρ : IsLocallyConstant ρ) (H : Hgt) :
    ∑ z, Q.jointHeightMass K n ρ H z = Q.heightMass K n H := by
  let s := fun z => {x | ∃ hx : x ∈ K, Q.height (n * x) = H ∧ ρ ⟨x, hx⟩ = z}
  have hm (z) : MeasurableSet (s z) := by
    have he : s z = Subtype.val '' {x : K | Q.height (n * x.val) = H ∧ ρ x = z} := by
      ext x
      constructor
      · rintro ⟨hx,h⟩
        exact ⟨⟨x,hx⟩, h, rfl⟩
      · rintro ⟨x,h,rfl⟩
        exact ⟨x.property, h⟩
    rw [he]
    exact (ho.isOpenMap_subtype_val _ (((Q.locallyConstant_height.comp_continuous
      (continuous_const.mul continuous_subtype_val)).isOpen_fiber H).inter
        (hρ.isOpen_fiber z))).measurableSet
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset Z)) s := by
    intro a _ b _ hab
    apply Set.disjoint_left.mpr
    rintro x ⟨hx, _, ha⟩ ⟨_, _, hb⟩
    exact hab (ha.symm.trans hb)
  have hu : (⋃ z ∈ (Finset.univ : Finset Z), s z) = {x | x ∈ K ∧ Q.height (n * x) = H} := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    constructor
    · rintro ⟨_, hx, he, _⟩
      exact ⟨hx, he⟩
    · rintro ⟨hx, he⟩
      exact ⟨ρ ⟨x, hx⟩, hx, he, rfl⟩
  have hf (z) : (dg) (s z) ≠ ⊤ :=
    ((measure_mono (show s z ⊆ (K : Set _) from fun _ ⟨hx, _⟩ => hx)).trans_lt
      hc.measure_lt_top).ne
  unfold heightMass jointHeightMass
  rw [← Finset.sum_div, ← measureReal_biUnion_finset hd (fun z _ => hm z) (fun z _ => hf z), hu]

/-- Integration of an arbitrary function of the height reduces to a
finite sum with probability coefficients and the mass of `K` outside. -/
theorem integral_heightMass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ho : IsOpen (K : Set (rationalPoints G))) (hc : IsCompact (K : Set (rationalPoints G)))
    (s : Finset (rationalCharacters M →+ ℝ)) (hs : ∀ x : K, Q.height (n * x.val) ∈ s)
    (χ : (Hgt) → E) :
    (∫ x in (K : Set (rationalPoints G)), χ (Q.height (n * x)) ∂(dg)) =
      (dg).real K • ∑ H ∈ s, Q.heightMass K n H • χ H := by
  classical
  let A := fun H => {x | x ∈ K ∧ Q.height (n * x) = H}
  have hm (H) : MeasurableSet (A H) :=
    (ho.inter ((Q.locallyConstant_height.comp_continuous
      (continuous_const.mul continuous_id)).isOpen_fiber H)).measurableSet
  have hf (H) : (dg) (A H) ≠ ⊤ :=
    ((measure_mono (show A H ⊆ (K : Set _) from fun _ h => h.1)).trans_lt hc.measure_lt_top).ne
  have hp : 0 < (dg).real K := ENNReal.toReal_pos
    (ho.measure_pos (RationalLie.groupHaar B) ⟨1, K.one_mem⟩).ne' hc.measure_lt_top.ne
  have he : (K : Set (rationalPoints G)).indicator (fun x => χ (Q.height (n * x))) =
      fun x => ∑ H ∈ s, (A H).indicator (fun _ => χ H) x := by
    funext x
    by_cases hx : x ∈ K
    · simp [A, Set.indicator_apply, hx, hs ⟨x, hx⟩, eq_comm]
    · simp [A, hx]
  rw [← integral_indicator ho.measurableSet, he, integral_finsetSum s
    (fun H _ => (integrableOn_const (C := χ H) (hf H)).integrable_indicator (hm H)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [integral_indicator_const _ (hm H), smul_smul, heightMass,
    mul_div_cancel₀ _ hp.ne']

theorem sum_heightMass
    (ho : IsOpen (K : Set (rationalPoints G))) (hc : IsCompact (K : Set (rationalPoints G)))
    (s : Finset (rationalCharacters M →+ ℝ)) (hs : ∀ x : K, Q.height (n * x.val) ∈ s) :
    ∑ H ∈ s, Q.heightMass K n H = 1 := by
  have hp : 0 < (dg).real K := ENNReal.toReal_pos
    (ho.measure_pos (RationalLie.groupHaar B) ⟨1, K.one_mem⟩).ne' hc.measure_lt_top.ne
  have he := Q.integral_heightMass K n ho hc s hs (fun _ => (1 : ℝ))
  rw [setIntegral_const] at he
  simp only [smul_eq_mul, mul_one] at he
  exact mul_left_cancel₀ hp.ne' (he.symm.trans (mul_one _).symm)

end Langlands.Endoscopy.Weighted.LocalParabolic
