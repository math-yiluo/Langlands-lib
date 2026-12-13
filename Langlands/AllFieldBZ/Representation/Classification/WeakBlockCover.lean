import Langlands.AllFieldBZ.Representation.Classification.WeakBlockChamber
import Langlands.Group.GL.CartanProof
import Langlands.Group.GL.CentralQuotientMeasure

/-! # Cartan cover by translates of principal double cosets -/
noncomputable section
namespace Langlands.AllFieldBZ.WeakBlock
open Langlands.GeneralLinear Langlands.StrictCartanBound
open MeasureTheory Topology Langlands.Jacquet
open scoped NNReal ENNReal
variable {F : LocalFieldPackage.{0}} (T : F.TopologicalData) {n : ℕ}

theorem decompose (g : GeneralLinear (n+1) F.Carrier) :
    ∃ (m : Fin n → ℕ), ∃ a ∈ integral T n, ∃ b ∈ integral T n,
      QuotientGroup.mk (s := Subgroup.center _) g =
        QuotientGroup.mk (a * radial T n (.ofAdd m) * b⁻¹) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let v := ValuativeRel.valuation F.Carrier
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F.Carrier
  have hπ : e (v (T.uniformizerUnit : F.Carrier)) = WithZero.exp (-1) :=
    T.discreteValuation_uniformizer
  have hu : Iwasawa.IsUniformizingElement v T.uniformizerUnit := by
    constructor
    · rw [← e.strictMono.lt_iff_lt, hπ, map_one, WithZero.exp_lt_one_iff]
      norm_num
    · intro x hx
      have hv : e (v x) ≠ 0 := by simpa [e,v] using hx
      refine ⟨-WithZero.log (e (v x)), e.injective ?_⟩
      rw [map_zpow₀]
      change e (v x) = e (v (T.uniformizerUnit : F.Carrier)) ^ _
      rw [hπ, ← WithZero.exp_zsmul]
      simp [WithZero.exp_log hv]
  obtain ⟨l,hl,a,ha,b,hb,rfl⟩ := Cartan.exists_cartan hu (n+1) g
  let d := -l (Fin.last n)
  let lam : Fin (n+1) → ℤ := fun i => l i + d
  have hn : CartanQuotient.Normalized lam := by
    refine ⟨fun i j h => add_le_add_left (hl h) _, fun i => ?_, Fin.last n, by simp [lam,d]⟩
    exact sub_nonneg.mpr (hl (Fin.le_last i))
  refine ⟨gap lam,a,ha,b⁻¹,(integral T n).inv_mem hb,?_⟩
  have he : exponent (gap lam) = lam := (normalized_eq_sum lam hn).symm
  have hshift : Iwasawa.torus T.uniformizerUnit lam =
      GeneralLinear.scalar (T.uniformizerUnit ^ d) * Iwasawa.torus T.uniformizerUnit l := by
    apply Units.ext
    simp only [Iwasawa.torus_val, Units.val_mul, GeneralLinear.scalar,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [lam, zpow_add, mul_comm]
  let q := QuotientGroup.mk' (Subgroup.center (GeneralLinear (n+1) F.Carrier))
  have hz : q (GeneralLinear.scalar (T.uniformizerUnit ^ d)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (GeneralLinear.scalarToCenter _).property
  change q _ = q _
  rw [inv_inv, radial_eq, he, hshift, map_mul, map_mul, map_mul, map_mul, map_mul, hz, one_mul]

section Translates
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def translate (K : OpenSubgroup G) (a b g : G) : Set (G ⧸ Subgroup.center G) :=
  (fun z => z * QuotientGroup.mk b) ⁻¹' ((fun z => (QuotientGroup.mk a)⁻¹ * z) ⁻¹'
    centralCell K g)

omit [IsTopologicalGroup G] in
theorem translate_mem (K : OpenSubgroup G) (a b g : G) (z : G ⧸ Subgroup.center G) :
    z ∈ translate K a b g ↔ ∃ u ∈ K, ∃ k ∈ K,
      z = QuotientGroup.mk (a * (u * g * k) * b⁻¹) := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  change (q a)⁻¹ * (z * q b) ∈ centralCell K g ↔ _
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨u,hu,k,hk,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hw
    refine ⟨u,hu,k,hk,?_⟩
    change z = q _
    change q _ = _ at he
    rw [map_mul, map_mul, map_inv, he, mul_inv_cancel_left, mul_inv_cancel_right]
  · rintro ⟨u,hu,k,hk,rfl⟩
    change (q a)⁻¹ * (q _ * q b) ∈ _
    rw [map_mul, map_inv, inv_mul_cancel_right, map_mul, inv_mul_cancel_left]
    exact ⟨_, DoubleCoset.mem_doubleCoset.mpr ⟨u,hu,k,hk,rfl⟩, rfl⟩

theorem measure_translate [MeasurableSpace (G ⧸ Subgroup.center G)]
    [BorelSpace (G ⧸ Subgroup.center G)] (μ : Measure (G ⧸ Subgroup.center G))
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (K : OpenSubgroup G) (a b g : G) :
    μ (translate K a b g) = μ (centralCell K g) := by
  rw [translate, measure_preimage_mul_right, measure_preimage_mul]

end Translates

theorem reps :
    letI := T.topology
    ∀ K : OpenSubgroup (GeneralLinear (n+1) F.Carrier),
      ∃ S : Finset (integral T n), ∀ g ∈ integral T n, ∃ a : S, ∃ u ∈ K,
        g = a.val.val * u := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.generalLinearTopologicalGroup (n+1)
  intro K
  have h : IsCompact (integral T n : Set (GeneralLinear (n+1) F.Carrier)) :=
    isCompact_integralRange F.Carrier _
  obtain ⟨S,hS⟩ := h.elim_finite_subcover
    (fun c : integral T n => (fun x => c.val⁻¹ * x) ⁻¹' (K : Set (GeneralLinear (n+1) F.Carrier)))
    (fun _ => K.isOpen.preimage (continuous_const.mul continuous_id))
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩, by change x⁻¹ * x ∈ K; simp⟩)
  refine ⟨S, fun g hg => ?_⟩
  obtain ⟨a,ha,hu⟩ := Set.mem_iUnion₂.mp (hS hg)
  exact ⟨⟨a,ha⟩,a.val⁻¹ * g,hu,(mul_inv_cancel_left _ _).symm⟩


private theorem fixed_conj {G V : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (K : OpenSubgroup G) (v : V) (hv : ∀ k ∈ K, ρ k v = v)
    (a : G) (ha : ∀ k ∈ K, a * k * a⁻¹ ∈ K) :
    ρ a⁻¹ v ∈ fixedVectors ρ K.toSubgroup := by
  intro k
  change ρ (k : G) (ρ a⁻¹ v) = _
  have h := hv _ (ha k k.property)
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply] at h
  calc _ = ρ a⁻¹ (ρ a (ρ (k : G) (ρ a⁻¹ v))) := by
          conv_rhs => rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
       _ = _ := by rw [h]

set_option maxHeartbeats 800000 in
theorem estimates {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear (n+1) F.Carrier) V) :
    letI := T.topology
    let G := GeneralLinear (n+1) F.Carrier
    let Q := G ⧸ Subgroup.center G
    ∀ [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q) [μ.IsHaarMeasure],
    IsAdmissible ρ → Classification.WeakJacquetBounds T ρ →
    ∀ (c : UnitaryCentralCharacter ρ) (ℓ : SmoothDual ρ) (v : V)
      (s : Fin n → ℝ), (∀ i, Real.sqrt (weight T i) < s i) →
      ∃ (E : (Fin n → ℕ) → Set Q) (C : ℝ) (A : ℝ≥0∞),
        0 ≤ C ∧ A < ⊤ ∧ (⋃ m, E m) = Set.univ ∧
        (∀ m, μ (E m) ≤ ENNReal.ofReal ((∏ i, weight T i ^ m i)⁻¹) * A) ∧
        ∀ m z, z ∈ E m → ‖c.coefficientNorm (ℓ : Module.Dual ℂ V) v z‖ₑ ≤
          ENNReal.ofReal (C * ∏ i, s i ^ m i) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (n+1)
  intro G Q _ _ μ _ hadm hexp c ℓ v s hs
  have hq := (glBlockCentralQuotientTopology F T (n+1)).1
  let : T2Space Q := hq.2.1
  let : LocallyCompactSpace Q := hq.2.2.1
  let : SecondCountableTopology Q := hq.2.2.2.1
  let : μ.IsMulRightInvariant := haar_centralQuotient_isMulRightInvariant μ
  obtain ⟨U,hU⟩ := hadm.1 v
  obtain ⟨L,hL⟩ := ℓ.property
  obtain ⟨K,hK,hKL,hN,hf⟩ := basis T (n := n) _ ((U ⊓ L).isOpen.mem_nhds (U ⊓ L).one_mem)
  obtain ⟨S,hS⟩ := reps T K
  let I := ↥S × ↥S
  let a : I → G := fun p => p.1.val.val
  let b : I → G := fun p => p.2.val.val
  let x (p : I) := ρ (b p)⁻¹ v
  let φ (p : I) := ρ.dual (a p)⁻¹ (ℓ : Module.Dual ℂ V)
  have hx (p : I) : x p ∈ fixedVectors ρ K.toSubgroup :=
    fixed_conj ρ K v (fun k hk => hU ⟨k,(hKL hk).1⟩) _ (hN _ p.2.val.property)
  have hφ (p : I) : φ p ∈ fixedVectors ρ.dual K.toSubgroup :=
    fixed_conj ρ.dual K _ (fun k hk => hL ⟨k,(hKL hk).2⟩) _ (hN _ p.1.val.property)
  choose C hC hbound using fun p => bound T ρ hadm hexp hK hf s hs ⟨x p,hx p⟩ (φ p) (hφ p)
  let t (m : Fin n → ℕ) (p : I) := translate K (a p) (b p) (radial T n (.ofAdd m))
  let D := μ (QuotientGroup.mk '' (K : Set G))
  have hD : D < ⊤ := (hK.image QuotientGroup.continuous_mk).measure_lt_top
  refine ⟨fun m => ⋃ p, t m p, ∑ p, C p, ∑ _p : I, D,
    Finset.sum_nonneg (fun p _ => (hC p).le), ENNReal.sum_lt_top.mpr (fun _ _ => hD), ?_, ?_, ?_⟩
  · apply Set.eq_univ_of_forall
    intro z
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨m,y,hy,w,hw,hg⟩ := decompose T g
    obtain ⟨i,u,hu,rfl⟩ := hS y hy
    obtain ⟨j,k,hk,rfl⟩ := hS w hw
    refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨(i,j), (translate_mem _ _ _ _ _).mpr
      ⟨u,hu,k⁻¹,K.inv_mem hk,?_⟩⟩⟩
    rw [hg,mul_inv_rev]
    simp only [a,b,mul_assoc]
  · intro m
    refine (measure_iUnion_fintype_le μ (t m)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => (measure_translate μ K (a p) (b p) _).le.trans
      (radial_volume T m hK hf μ).le
  · intro m z hz
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hz
    obtain ⟨u,hu,k,hk,rfl⟩ := (translate_mem _ _ _ _ _).mp hp
    have he (y : V) : φ p y = (ℓ : Module.Dual ℂ V) (ρ (a p) y) := by
      change (ℓ : Module.Dual ℂ V) (ρ ((a p)⁻¹)⁻¹ y) = _
      rw [inv_inv]
    have hleft (y : V) : φ p (ρ u y) = φ p y := by
      have h := congrArg (fun f : Module.Dual ℂ V => f y) (hφ p ⟨u⁻¹,K.inv_mem hu⟩)
      change φ p (ρ (u⁻¹)⁻¹ y) = _ at h
      rwa [inv_inv] at h
    have hright : ρ k (x p) = x p := hx p ⟨k,hk⟩
    rw [Real.enorm_of_nonneg (c.coefficientNorm_nonneg _ _ _),
      UnitaryCentralCharacter.coefficientNorm_mk]
    apply ENNReal.ofReal_le_ofReal
    change ‖(ℓ : Module.Dual ℂ V) (ρ _ v)‖ ≤ _
    rw [map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply, ← he,
      map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply, hleft]
    change ‖φ p (ρ _ (ρ k (x p)))‖ ≤ _
    rw [hright]
    exact (hbound p m).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := C) (fun i _ => (hC i).le) (Finset.mem_univ _))
      (Finset.prod_nonneg fun i _ => pow_nonneg ((Real.sqrt_nonneg _).trans (hs i).le) _))

end Langlands.AllFieldBZ.WeakBlock
