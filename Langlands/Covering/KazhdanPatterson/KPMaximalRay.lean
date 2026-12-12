import Langlands.Covering.KazhdanPatterson.RefinedCoverJacquetRepresentation
import Langlands.Covering.KazhdanPatterson.KPCasselmanSufficiency
import Langlands.Covering.KazhdanPatterson.KPIntertwinerNonvanishing
import Langlands.Group.GL.TwoBlockUnipotent
import Langlands.Representation.Jacquet.IwahoriSquareIntegrableBound

/-! # The volume factor of a maximal ray in a cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Jacquet MeasureTheory Filter
open NormalizedTwoCocycle.Extension (projection)
open scoped ENNReal

attribute [local instance] trivialCoefficientAction

universe u v

private theorem index_gt_one_of_excluded {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    {N M O : Subgroup G} (hN : IsClosed (N : Set G)) (hM : M ≤ Subgroup.normalizer (N : Set G))
    {g : G} (h : IsIwahoriContraction K N M O g) {x : G} (hx : x ∈ N) (hxK : x ∉ K) :
    1 < iwahoriIndex K N g := by
  by_contra hle
  have hne := iwahoriIndex_ne_zero hK hN (hM h.mem_levi)
  have he : iwahoriIndex K N g = 1 := by omega
  have hl : K.toSubgroup ⊓ N ≤ conjRadicalPiece K N g := Subgroup.relIndex_eq_one.mp he
  obtain ⟨j, hj⟩ := h.exhaust x hx
  have hm : g ^ j * x * (g ^ j)⁻¹ ∈ K.toSubgroup ⊓ N :=
    ⟨hj, (Subgroup.mem_normalizer_iff.mp (hM (M.pow_mem h.mem_levi j)) x).mp hx⟩
  clear hj
  apply hxK
  induction j with
  | zero => simpa using hm.1
  | succ j ih =>
    obtain ⟨y, hy, heq⟩ := mem_conjRadicalPiece.mp (hl hm)
    apply ih
    have : g ^ j * x * (g ^ j)⁻¹ = y := by
      calc
        _ = g⁻¹ * (g ^ (j+1) * x * (g ^ (j+1))⁻¹) * g := by group
        _ = y := by rw [← heq]; group
    rwa [this]

private theorem unique_triple {G : Type u} [Group G] [TopologicalSpace G]
    (T : ClosedSemidirect.Triple G) (O : Subgroup G) (hO : ∀ x ∈ O, x ∈ T.P → x = 1) :
    ∀ l ∈ O, ∀ m ∈ T.M, ∀ u ∈ T.U, ∀ l' ∈ O, ∀ m' ∈ T.M, ∀ u' ∈ T.U,
      l * m * u = l' * m' * u' → l = l' ∧ m = m' ∧ u = u' := by
  intro l hl m hm u hu l' hl' m' hm' u' hu' he
  rw [mul_assoc, mul_assoc] at he
  have e : l'⁻¹ * l = m' * u' * (m * u)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, he, inv_mul_cancel_left]
  have el := hO _ (O.mul_mem (O.inv_mem hl') hl) (by
    rw [e]
    exact T.P.mul_mem (T.P.mul_mem (T.M_le_P hm') (T.U_le_P hu'))
      (T.P.inv_mem (T.P.mul_mem (T.M_le_P hm) (T.U_le_P hu))))
  obtain rfl := inv_mul_eq_one.mp el
  have he' := mul_left_cancel he
  have em : m'⁻¹ * m ∈ T.M ⊓ T.U := by
    refine ⟨T.M.mul_mem (T.M.inv_mem hm') hm, ?_⟩
    rw [show m'⁻¹ * m = u' * u⁻¹ by rw [eq_mul_inv_iff_mul_eq, mul_assoc, he', inv_mul_cancel_left]]
    exact T.U.mul_mem hu' (T.U.inv_mem hu)
  rw [T.intersection, Subgroup.mem_bot, inv_mul_eq_one] at em
  subst m'
  exact ⟨rfl, rfl, mul_left_cancel he'⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

private theorem exists_ne_one_radical (B : BlockShape (m + 1)) (hB : B.length = 2) :
    letI := D.topology
    ∃ x ∈ (kpParabolicTriple σ D hn B).U, x ≠ 1 := by
  let := D.topology
  let X : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    Matrix.of fun i j => if B.coordinateBlock i < B.coordinateBlock j then 1 else 0
  have he (i j : Fin B.length) (a : Fin (B.size i)) (b : Fin (B.size j)) :
      X (B.index i a) (B.index j b) = if i < j then 1 else 0 := by
    change X (B.indexEquiv ⟨i,a⟩) (B.indexEquiv ⟨j,b⟩) = _
    simp [X, BlockShape.coordinateBlock]
  have hX : B.IsStrictUpper X := fun i j a b h => (he i j a b).trans (ite_eq_right (not_lt.mpr h))
  let u : B.unipotentSubgroup F := ⟨_, BlockShape.unipotentOfStrictUpper_mem hB hX⟩
  refine ⟨kpRadicalSection σ hn B u, ⟨u, rfl⟩, fun h => ?_⟩
  have hu := congrArg (projection σ) h
  rw [projection_kpRadicalSection, map_one] at hu
  have hu' : 1 + X = 1 := congrArg Units.val hu
  have h0 : X = 0 := add_left_cancel (hu'.trans (add_zero _).symm)
  let i : Fin B.length := ⟨0, by omega⟩
  let j : Fin B.length := ⟨1, by omega⟩
  have hij := he i j ⟨0, B.positive i⟩ ⟨0, B.positive j⟩
  rw [h0, Matrix.zero_apply, ite_eq_left (show i < j from Nat.zero_lt_one)] at hij
  exact zero_ne_one hij

/-- The maximal contracting ray has inverse half modulus of norm strictly above one. -/
theorem one_lt_norm_maximal_inverseHalfModulus (i : Fin (m + 1 - 1)) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
    letI := D.locallyCompactSpace
    let B := kpMaximalJacquetShape (m + 1) i
    1 < ‖((kpParabolicTriple σ D hn B).inverseHalfModulus
      (kpLeviPrefixUniformizerPower σ B 1) : ℂ)‖ := by
  let := D.topology
  let := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let := D.locallyCompactSpace
  let := D.t2Space
  let B := kpMaximalJacquetShape (m + 1) i
  let T := kpParabolicTriple σ D hn B
  let z : Subgroup.center T.M :=
    ⟨kpLeviPrefixUniformizerPower σ B 1, kpLeviPrefixUniformizerPower_mem_center σ B 1⟩
  obtain ⟨x, hx, hx1⟩ := exists_ne_one_radical σ D hn B rfl
  obtain ⟨L, hL, hLx, hdata⟩ := exists_kpBlockIwahoriContractions σ D hn {x}ᶜ
    (isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hx1))
  obtain ⟨a, ha, hmono⟩ := kpLeviPrefixUniformizerPower_strictProjection σ hn i
  have h := (hdata B).2.2 z a ha hmono
  have hi := index_gt_one_of_excluded hL T.closed_U T.normalizes h hx (fun hx' => hLx hx' rfl)
  have he : ‖(T.inverseHalfModulus z.val : ℂ)‖ ^ 2 = (iwahoriIndex L T.U z.val : ℝ) :=
    norm_closedInverseHalfCharacter_sq hL T.closed_U T.M T.normalizes z.val h.upper
  have hi' : (1 : ℝ) < iwahoriIndex L T.U z.val := by exact_mod_cast hi
  change 1 < ‖(T.inverseHalfModulus z.val : ℂ)‖
  nlinarith [norm_nonneg (T.inverseHalfModulus z.val : ℂ)]

/-- Every eigenvalue of the operator belongs to the closed unit disc. -/
def HasUnitDiscSpectrum {V : Type v} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) : Prop := ∀ (a : ℂ) (v : V), v ≠ 0 → A v = a • v → ‖a‖ ≤ 1

theorem HasUnitDiscSpectrum.of_equiv {G : Type*} [Group G]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {τ : Representation ℂ G W} (e : ρ.Equiv τ) (z : G)
    (h : HasUnitDiscSpectrum (τ z)) : HasUnitDiscSpectrum (ρ z) := by
  intro a v hv he
  refine h a (e.toIntertwiningMap v) (fun h0 => hv (e.toLinearEquiv.injective ?_)) ?_
  · exact h0.trans (map_zero e.toLinearEquiv).symm
  · rw [← e.toIntertwiningMap.isIntertwining, he, map_smul]

set_option maxHeartbeats 1500000 in
/-- Square integrability bounds the spectrum of the normalized maximal Jacquet ray. -/
theorem maximal_unitDisc_of_squareIntegrable
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (π : KPGenuineSmoothRep.{v, u} σ D.topology ε) (i : Fin (m + 1 - 1)) :
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [Measure.IsHaarMeasure μ], π.obj.IsAdmissible →
      π.obj.IsSquareIntegrableModuloCenter μ →
      let B := kpMaximalJacquetShape (m + 1) i
      HasUnitDiscSpectrum (((kpNormalizedJacquet σ D hn ε B).obj π).obj.representation
        (kpLeviPrefixUniformizerPower σ B 1)) := by
  let := D.topology
  let := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let := D.locallyCompactSpace
  let := D.t2Space
  intro Q μ _ hadm hsq
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let B := kpMaximalJacquetShape (m + 1) i
  let T := kpParabolicTriple σ D hn B
  let O := kpOppositeParabolicTriple σ D hn B
  let z : Subgroup.center T.M :=
    ⟨kpLeviPrefixUniformizerPower σ B 1, kpLeviPrefixUniformizerPower_mem_center σ B 1⟩
  apply HasUnitDiscSpectrum.of_equiv (kpNormalizedJacquetCoinvariantEquiv B σ D hn ε π) z.val
  intro a v hv he
  let q : ℂ := T.inverseHalfModulus z.val
  have hq : q ≠ 0 := Units.ne_zero _
  have he' : action π.obj.representation T.U T.M T.normalizes z.val v = (q⁻¹ * a) • v := by
    change q • action π.obj.representation T.U T.M T.normalizes z.val v = a • v at he
    rw [mul_smul, ← he, inv_smul_smul₀ hq]
  obtain ⟨L, hvL⟩ := Jacquet.isSmooth_action π.obj.representation T.U T.M T.normalizes
    π.obj.isSmooth v
  obtain ⟨W, hW, hWL⟩ := isOpen_induced_iff.mp L.isOpen
  have h1 : (1 : σ.Extension) ∈ W := by
    have : (1 : T.M) ∈ (Subtype.val : T.M → σ.Extension) ⁻¹' W := by
      rw [hWL]
      exact L.one_mem
    exact this
  obtain ⟨K, hK, hKW, hdata⟩ := exists_kpBlockIwahoriContractions σ D hn W (hW.mem_nhds h1)
  have hvK : v ∈ fixedVectors (action π.obj.representation T.U T.M T.normalizes)
      (K.toSubgroup.comap T.M.subtype) := by
    intro x
    have hx : (x : T.M) ∈ (L : Set T.M) := by rw [← hWL]; exact hKW x.property
    exact hvL ⟨x.val, hx⟩
  obtain ⟨b, hb, hmono⟩ := kpLeviPrefixUniformizerPower_strictProjection σ hn i
  have h := (hdata B).2.2 z b hb hmono
  have hidx : ‖q‖ ^ 2 = (iwahoriIndex K T.U z.val : ℝ) :=
    norm_closedInverseHalfCharacter_sq hK T.closed_U T.M T.normalizes z.val h.upper
  have hi : 1 < iwahoriIndex K T.U z.val := by
    have hq' : 1 < ‖q‖ := one_lt_norm_maximal_inverseHalfModulus σ D hn i
    have hi' : (1 : ℝ) < iwahoriIndex K T.U z.val := by nlinarith
    exact_mod_cast hi'
  have hd : ∀ x ∈ O.U, x ∈ T.P → x = 1 := by
    intro x hx hp
    change x ∈ (kpOppositeRadicalSection σ hn B).range at hx
    obtain ⟨u, rfl⟩ := hx
    change projection σ (kpOppositeRadicalSection σ hn B u) ∈ B.parabolic F at hp
    rw [projection_kpOppositeRadicalSection] at hp
    have hu := B.eq_one_of_mem_oppositeUnipotentSubgroup_of_mem_parabolic F u.property hp
    rw [show u = 1 from Subtype.ext hu, map_one]
  have hc : ∀ x ∈ T.M, x * z.val.val = z.val.val * x := fun x hx =>
    congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property ⟨x, hx⟩)
  obtain ⟨c, hL⟩ := hsq
  have hbound := iwahoriIndex_mul_enorm_sq_lt_one μ π.obj.representation π.obj.isSmooth c K hK
    T.U T.M O.U T.closed_U T.normalizes O.normalizes (unique_triple T O.U hd)
    (center_le_leviPreimage B σ) z.val.val z.val.val h h.isWeakIwahoriContraction
    (Commute.refl _) hc hc (hadm.2 K) (q⁻¹ * a) (q⁻¹ * a) v hv hvK he' he' hi hL
  have hreal : (iwahoriIndex K T.U z.val : ℝ) * ‖q⁻¹ * a‖ ^ 2 < 1 := by
    apply ENNReal.ofReal_lt_one.mp
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact hbound
  rw [norm_mul, norm_inv, mul_pow, inv_pow, ← mul_assoc, ← hidx,
    mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)), one_mul] at hreal
  exact ((sq_lt_one_iff₀ (norm_nonneg _)).mp hreal).le

end Langlands.KazhdanPatterson
