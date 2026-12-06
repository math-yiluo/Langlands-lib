import Langlands.Covering.GlobalMetaplecticTensorProduct
import Langlands.Global.AdelicBlockCompactEmbedding
import Langlands.Global.Arithmetic.IdeleClassPowerQuotientProfiniteProof
import Langlands.Global.AdelicRepresentationHeightPropernessProof

/-! # Finite determinant representatives for the metaplectic Levi -/

noncomputable section

open Filter Topology Langlands.Global
open Langlands.GeneralLinear (BlockShape)

universe u v

namespace Langlands.Covering.GenuineAutomorphic

section Determinants

variable {R : Type u} [CommRing R] {d : ℕ}

private def determinantSection (i : Fin d) : Rˣ →* Langlands.GeneralLinear d R :=
  (Units.map (Matrix.diagonalRingHom (Fin d) R)).comp
    (MulEquiv.piUnits.symm.toMonoidHom.comp (MonoidHom.mulSingle (fun _ : Fin d => Rˣ) i))

private theorem determinant_determinantSection (i : Fin d) (a : Rˣ) :
    Matrix.GeneralLinearGroup.det (determinantSection i a) = a := by
  classical
  apply Units.ext
  change (Matrix.diagonal (fun j => ↑(Pi.mulSingle (M := fun _ => Rˣ) i a j))).det =
    (a : R)
  rw [Matrix.det_diagonal, Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j _ hj
    rw [Pi.mulSingle_eq_of_ne hj]
    rfl
  · simp

private theorem continuous_determinantSection [TopologicalSpace R] (i : Fin d) :
    Continuous (determinantSection (R := R) i) := by
  have h : Continuous (Matrix.diagonalRingHom (Fin d) R) :=
    continuous_matrix fun a b =>
      continuous_if_const _ (fun _ => continuous_apply a) (fun _ => continuous_const)
  exact (h.units_map _).comp
    (ContinuousMulEquiv.piUnits.symm.continuous.comp
      (continuous_mulSingle (A := fun _ : Fin d => Rˣ) i))

end Determinants

section RationalPower

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E]
  {p : E →* AdelicGL K r} {B : BlockShape r} {n : ℕ}
  {s : RationalGL K r →* E} {hs : p.comp s = AdelicGL.rational K r}

theorem mem_coveredLeviRationalPowerSubgroup_of_determinants (m : coveredLevi p B)
    (h : ∀ i, ∃ (a : Kˣ) (z : Ideles K),
      Matrix.GeneralLinearGroup.det (coveredLeviCoordinates p B m i) =
        diagonalUnits K a * z ^ n) :
    m ∈ coveredLeviRationalPowerSubgroup p B n s hs := by
  choose a z hz using h
  let g : B.Levi K := fun i => determinantSection ⟨0, B.positive i⟩ (a i)
  let γ := B.leviEquiv K g
  let x := coveredLeviRationalLift p B s hs γ
  have hx : x ∈ coveredLeviRationalPowerSubgroup p B n s hs :=
    le_sup_left (a := (coveredLeviRationalLift p B s hs).range) (show
      x ∈ (coveredLeviRationalLift p B s hs).range from ⟨γ, rfl⟩)
  have hcoord (i : Fin B.length) :
      coveredLeviCoordinates p B x i = AdelicGL.rational K (B.size i) (g i) := by
    apply Units.ext
    ext j k
    rw [coveredLeviCoordinates_apply]
    change p (s (B.leviEmbedding K g)) (B.index i j) (B.index i k) = _
    rw [show p (s (B.leviEmbedding K g)) = AdelicGL.rational K r (B.leviEmbedding K g)
      from DFunLike.congr_fun hs _, AdelicGL.rational_apply, B.leviEmbedding_apply_same]
    rfl
  have hy : x⁻¹ * m ∈ coveredLeviPowerSubgroup p B n := by
    rw [mem_coveredLeviPowerSubgroup_iff]
    intro i
    refine ⟨z i, ?_⟩
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hcoord, AdelicGL.rational,
      Matrix.GeneralLinearGroup.map_det, hz, g, determinant_determinantSection]
    change z i ^ n = (diagonalUnits K (a i))⁻¹ * (diagonalUnits K (a i) * z i ^ n)
    rw [inv_mul_cancel_left]
  simpa only [mul_inv_cancel_left] using
    (coveredLeviRationalPowerSubgroup p B n s hs).mul_mem hx
      (show x⁻¹ * m ∈ coveredLeviRationalPowerSubgroup p B n s hs from
        le_sup_right (b := coveredLeviPowerSubgroup p B n) hy)

end RationalPower

section InfinitePowers

variable {K : Type u} [Field K] [NumberField K]

private abbrev infiniteUnitsPi :
    (InfiniteAdeles K)ˣ ≃ₜ* (∀ v : InfinitePlace K, v.Completionˣ) :=
  ContinuousMulEquiv.piUnits

theorem isOpen_infiniteIdelePowers (n : ℕ) (hn : 0 < n) :
    IsOpen ((powMonoidHom (α := (InfiniteAdeles K)ˣ) n).range :
      Set (InfiniteAdeles K)ˣ) := by
  let e := infiniteUnitsPi (K := K)
  let S (v : InfinitePlace K) := ((powMonoidHom (α := v.Completionˣ) n).range :
    Set v.Completionˣ)
  have ho : IsOpen (e ⁻¹' Set.pi Set.univ S) :=
    (isOpen_set_pi Set.finite_univ fun v _ =>
      Arithmetic.SUnitIdelePowerQuotient.isOpen_infinite_powers v n hn.ne').preimage
      e.continuous
  convert ho using 1
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    intro v _
    exact ⟨e y v, by simp only [powMonoidHom_apply, map_pow, Pi.pow_apply]⟩
  · intro hx
    have h (v : InfinitePlace K) : ∃ y : v.Completionˣ, y ^ n = e x v :=
      hx v (Set.mem_univ v)
    choose y hy using h
    refine ⟨e.symm y, e.injective ?_⟩
    rw [powMonoidHom_apply, map_pow, e.apply_symm_apply]
    exact funext hy

private def rationalInfiniteUnits : Kˣ →* (InfiniteAdeles K)ˣ :=
  Units.map (algebraMap K (InfiniteAdeles K))

private theorem denseRange_rationalInfiniteUnits :
    DenseRange (rationalInfiniteUnits (K := K)) := by
  let e := infiniteUnitsPi (K := K)
  have he : IsOpenEmbedding (Units.val : (InfiniteAdeles K)ˣ → InfiniteAdeles K) :=
    (IsOpenEmbedding.piMap fun v : InfinitePlace K =>
      IsOpenUnits.isOpenEmbedding_unitsVal (M := v.Completion)).comp
      e.toHomeomorph.isOpenEmbedding
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_forall
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨a, y, hy, hay⟩ := (NumberField.InfiniteAdeleRing.denseRange_algebraMap K).mem_nhds
    (he.isOpenMap.image_mem_nhds hU)
  have ha : a ≠ 0 := by
    intro h
    rw [h, map_zero] at hay
    exact y.ne_zero hay
  let b := Units.mk0 a ha
  have hb : rationalInfiniteUnits b = y := Units.ext hay.symm
  exact ⟨y, hy, b, hb⟩

private theorem exists_rational_mul_infiniteIdelePower (n : ℕ) (hn : 0 < n)
    (x : (InfiniteAdeles K)ˣ) :
    ∃ (a : Kˣ) (y : (InfiniteAdeles K)ˣ), x = rationalInfiniteUnits a * y ^ n := by
  let O := {t : (InfiniteAdeles K)ˣ |
    t⁻¹ * x ∈ (powMonoidHom (α := (InfiniteAdeles K)ˣ) n).range}
  have hO : IsOpen O :=
    (isOpen_infiniteIdelePowers n hn).preimage (continuous_inv.mul_const x)
  have hx : x ∈ O := by
    change x⁻¹ * x ∈ (powMonoidHom (α := (InfiniteAdeles K)ˣ) n).range
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  obtain ⟨a, ha⟩ := denseRange_rationalInfiniteUnits.exists_mem_open hO ⟨x, hx⟩
  rcases ha with ⟨y, hy⟩
  exact ⟨a, y, by
    change y ^ n = (rationalInfiniteUnits a)⁻¹ * x at hy
    rw [hy, mul_inv_cancel_left]⟩

end InfinitePowers

section IdeleQuotient

variable {K : Type u} [Field K] [NumberField K]

private abbrev IdelePowerClass (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  IdeleClasses K ⧸ (powMonoidHom (α := IdeleClasses K) n).range

local instance (n : ℕ) : (powMonoidHom (α := IdeleClasses K) n).range.Normal where
  conj_mem a ha b := by simpa only [mul_comm b a, mul_inv_cancel_right] using ha

private def idelePowerClassMap (n : ℕ) : Ideles K →* IdelePowerClass K n :=
  (QuotientGroup.mk' (powMonoidHom (α := IdeleClasses K) n).range).comp
    (ideleClassMap K).toMonoidHom

private theorem isOpenMap_idelePowerClassMap (n : ℕ) :
    IsOpenMap (idelePowerClassMap (K := K) n) :=
  QuotientGroup.isOpenQuotientMap_mk.isOpenMap.comp
    QuotientGroup.isOpenQuotientMap_mk.isOpenMap

private theorem surjective_idelePowerClassMap (n : ℕ) :
    Function.Surjective (idelePowerClassMap (K := K) n) :=
  QuotientGroup.mk_surjective.comp QuotientGroup.mk_surjective

private theorem ideleClassMap_diagonal (a : Kˣ) :
    ideleClassMap K (diagonalUnits K a) = 1 :=
  (QuotientGroup.eq_one_iff _).2 ⟨a, rfl⟩

private theorem idelePowerClassMap_pow (n : ℕ) (z : Ideles K) :
    idelePowerClassMap n (z ^ n) = 1 := by
  change ((ideleClassMap K (z ^ n) : IdeleClasses K) : IdelePowerClass K n) = 1
  rw [map_pow, QuotientGroup.eq_one_iff (N := (powMonoidHom (α := IdeleClasses K) n).range)]
  exact ⟨ideleClassMap K z, rfl⟩

private theorem exists_rational_mul_power_of_class_one (n : ℕ) {z : Ideles K}
    (hz : idelePowerClassMap n z = 1) :
    ∃ (a : Kˣ) (y : Ideles K), z = diagonalUnits K a * y ^ n := by
  change ((ideleClassMap K z : IdeleClasses K) : IdelePowerClass K n) = 1 at hz
  obtain ⟨c, hc⟩ := (QuotientGroup.eq_one_iff
    (N := (powMonoidHom (α := IdeleClasses K) n).range) (ideleClassMap K z)).1 hz
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective c
  have h : ideleClassMap K (z * (y ^ n)⁻¹) = 1 := by
    change (QuotientGroup.mk' (principalIdeles K)) (z * (y ^ n)⁻¹) = 1
    change (QuotientGroup.mk' (principalIdeles K)) y = c at hy
    change c ^ n = ideleClassMap K z at hc
    simp only [map_mul, map_inv, map_pow, hy, hc]
    exact mul_inv_cancel _
  obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff _).1 h
  exact ⟨a, y, by rw [show diagonalUnits K a = z * (y ^ n)⁻¹ from ha, inv_mul_cancel_right]⟩

private def finiteIdelePowerClassMap (n : ℕ) : FiniteIdeles K →* IdelePowerClass K n :=
  (idelePowerClassMap n).comp (finiteIdelesInclusion K).toMonoidHom

private theorem isOpenMap_finiteIdelePowerClassMap (n : ℕ) (hn : 0 < n) :
    IsOpenMap (finiteIdelePowerClassMap (K := K) n) := by
  intro U hU
  let e := ideleProductEquiv K
  let P := (powMonoidHom (α := (InfiniteAdeles K)ˣ) n).range
  have h : finiteIdelePowerClassMap (K := K) n '' U =
      idelePowerClassMap n '' (e ⁻¹' ((P : Set (InfiniteAdeles K)ˣ) ×ˢ U)) := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨finiteIdelesInclusion K v, ?_, rfl⟩
      change e (e.symm (1, v)) ∈ (P : Set (InfiniteAdeles K)ˣ) ×ˢ U
      rw [e.apply_symm_apply]
      exact ⟨P.one_mem, hv⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨⟨x, hx⟩, hv⟩ :
          (e t).1 ∈ P ∧ (e t).2 ∈ U := ht
      change x ^ n = (e t).1 at hx
      refine ⟨(e t).2, hv, ?_⟩
      have he : t = (infiniteIdelesInclusion K x) ^ n * finiteIdelesInclusion K (e t).2 := by
        apply e.injective
        rw [← map_pow, map_mul]
        change e t = e (e.symm (x ^ n, 1)) * e (e.symm (1, (e t).2))
        rw [e.apply_symm_apply, e.apply_symm_apply]
        exact Prod.ext (by simpa only [Prod.fst_mul, mul_one] using hx.symm)
          (by simp only [Prod.snd_mul, one_mul])
      change idelePowerClassMap n (finiteIdelesInclusion K (e t).2) = idelePowerClassMap n t
      conv_rhs => rw [he, map_mul, idelePowerClassMap_pow, one_mul]
  rw [h]
  exact isOpenMap_idelePowerClassMap n _ <|
    ((isOpen_infiniteIdelePowers n hn).prod hU).preimage e.continuous

private theorem surjective_finiteIdelePowerClassMap (n : ℕ) (hn : 0 < n) :
    Function.Surjective (finiteIdelePowerClassMap (K := K) n) := by
  intro c
  obtain ⟨z, rfl⟩ := surjective_idelePowerClassMap n c
  let e := ideleProductEquiv K
  obtain ⟨a, x, hx⟩ := exists_rational_mul_infiniteIdelePower n hn (e z).1
  have haInf : (e (diagonalUnits K a)).1 = rationalInfiniteUnits a := Units.ext rfl
  let v := (e (diagonalUnits K a)).2⁻¹ * (e z).2
  have hz : z = diagonalUnits K a * (infiniteIdelesInclusion K x) ^ n *
      finiteIdelesInclusion K v := by
    apply e.injective
    rw [← map_pow, map_mul, map_mul]
    change e z = e (diagonalUnits K a) * e (e.symm (x ^ n, 1)) * e (e.symm (1, v))
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact Prod.ext (by simpa only [Prod.fst_mul, mul_one, haInf] using hx)
      (by simp only [Prod.snd_mul, mul_one, v, mul_inv_cancel_left])
  refine ⟨v, ?_⟩
  change idelePowerClassMap n (finiteIdelesInclusion K v) = idelePowerClassMap n z
  conv_rhs => rw [hz, map_mul, map_mul, idelePowerClassMap_pow]
  have ha : idelePowerClassMap n (diagonalUnits K a) = 1 := by
    change ((ideleClassMap K (diagonalUnits K a) : IdeleClasses K) : IdelePowerClass K n) = 1
    rw [ideleClassMap_diagonal]
    rfl
  rw [ha, one_mul, one_mul]

end IdeleQuotient

section FiniteRepresentatives

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

theorem determinant_adelicPair {d : ℕ} (a : InfiniteAdelicGL K d) (b : FiniteAdelicGL K d) :
    Matrix.GeneralLinearGroup.det (AdelicGL.pair K d a b) =
      (ideleProductEquiv K).symm (Matrix.GeneralLinearGroup.det a, Matrix.GeneralLinearGroup.det b) := by
  let e := ideleProductEquiv K
  apply e.injective
  rw [e.apply_symm_apply]
  apply Prod.ext
  · calc
      _ = Matrix.GeneralLinearGroup.det (AdelicGL.infinite K d (AdelicGL.pair K d a b)) :=
        (Matrix.GeneralLinearGroup.map_det (RingHom.fst (InfiniteAdeles K) (FiniteAdeles K)) _).symm
      _ = _ := congrArg Matrix.GeneralLinearGroup.det (AdelicGL.infinite_pair K d a b)
  · calc
      _ = Matrix.GeneralLinearGroup.det (AdelicGL.finite K d (AdelicGL.pair K d a b)) :=
        (Matrix.GeneralLinearGroup.map_det (RingHom.snd (InfiniteAdeles K) (FiniteAdeles K)) _).symm
      _ = _ := congrArg Matrix.GeneralLinearGroup.det (AdelicGL.finite_pair K d a b)

variable (B : BlockShape r)

private def finiteDeterminantSection (v : Fin B.length → FiniteIdeles K) :
    B.Levi (Adeles K) :=
  AdelicBlockParabolic.leviPair K B 1 (fun i => determinantSection ⟨0, B.positive i⟩ (v i))

private theorem continuous_finiteDeterminantSection :
    Continuous (finiteDeterminantSection (K := K) B) :=
  (AdelicBlockParabolic.continuous_leviPair K B).comp
    (continuous_const.prodMk (continuous_pi fun i =>
      (continuous_determinantSection ⟨0, B.positive i⟩).comp (continuous_apply i)))

private theorem finiteDeterminantSection_one :
    finiteDeterminantSection (K := K) B 1 = 1 := by
  ext i : 1
  change AdelicGL.pair K (B.size i) 1 (determinantSection ⟨0, B.positive i⟩ 1) = 1
  rw [map_one]
  exact (AdelicGL.split K (B.size i)).symm.map_one

private theorem infinite_leviEmbedding_finiteDeterminantSection (v : Fin B.length → FiniteIdeles K) :
    AdelicGL.infinite K r (B.leviEmbedding (Adeles K) (finiteDeterminantSection B v)) = 1 := by
  rw [finiteDeterminantSection, AdelicBlockParabolic.leviEmbedding_finiteOnly]
  exact AdelicGL.infinite_pair K r 1 _

private theorem determinant_finiteDeterminantSection (v : Fin B.length → FiniteIdeles K)
    (i : Fin B.length) :
    Matrix.GeneralLinearGroup.det (finiteDeterminantSection B v i) = finiteIdelesInclusion K (v i) := by
  change Matrix.GeneralLinearGroup.det (AdelicGL.pair K (B.size i) 1
    (determinantSection ⟨0, B.positive i⟩ (v i))) = _
  rw [determinant_adelicPair, map_one, determinant_determinantSection]
  rfl

variable {B} {E : Type v} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {n : ℕ}
  {s : RationalGL K r →* E} {hs : p.comp s = AdelicGL.rational K r}

/-- Finite level bounds the finite moves needed to reduce to a finite set of purely finite
right translates of the restriction to `H`. The left factor has height bounded by a fixed
multiple of the height of the original point. -/
theorem exists_finiteRepresentatives_coveredLevi (hr : 0 < r) (hn : 0 < n)
    (hp : IsOpenMap p) (hps : Function.Surjective p) {φ : coveredLevi p B → ℂ}
    (hφ : HasFiniteLevel (coveredLeviProjection p B) φ) :
    ∃ (C : ℝ), 0 ≤ C ∧ ∃ T : Finset (coveredLevi p B),
      (∀ t ∈ T, AdelicGL.infinite K r (p t) = 1) ∧
      ∀ m : coveredLevi p B, ∃ t ∈ T,
        ∃ (h : coveredLeviRationalPowerSubgroup p B n s hs) (k : coveredLevi p B),
          m = h.val * t * k ∧ AdelicGL.infinite K r (p k) = 1 ∧
          (∀ x, φ (x * k) = φ x) ∧
          AdelicMatrixHeight.height K r (p h.val) ≤ C * AdelicMatrixHeight.height K r (p m) := by
  classical
  let D := Fin B.length → FiniteIdeles K
  let Q := Fin B.length → IdelePowerClass K n
  let P := coveredLevi p B
  let δ : D → AdelicGL K r :=
    fun v => B.leviEmbedding (Adeles K) (finiteDeterminantSection B v)
  let Ht := AdelicMatrixHeight.height K r
  let L : ℝ := Ht 1 + 1
  have hL : 0 ≤ L := by
    have := AdelicMatrixHeight.one_le_height K r hr 1
    dsimp [L, Ht]
    linarith
  have hδ : Continuous δ :=
    (B.leviEmbeddingContinuous (Adeles K)).continuous.comp (continuous_finiteDeterminantSection B)
  have hδone : δ 1 = 1 := by
    dsimp [δ]
    rw [finiteDeterminantSection_one, map_one]
  have hδinf (v : D) : AdelicGL.infinite K r (δ v) = 1 :=
    infinite_leviEmbedding_finiteDeterminantSection B v
  have hlift (v : D) : ∃ k : P, p k = δ v := by
    obtain ⟨k, hk⟩ := hps (δ v)
    exact ⟨⟨k, show p k ∈ B.leviSubgroup (Adeles K) from
      hk.symm ▸ ⟨finiteDeterminantSection B v, rfl⟩⟩, hk⟩
  let q : D → Q := fun v i => finiteIdelePowerClassMap n (v i)
  have hqopen : IsOpenMap q :=
    IsOpenMap.piMap (f := fun _ : Fin B.length => finiteIdelePowerClassMap (K := K) n)
      (fun _ => isOpenMap_finiteIdelePowerClassMap n hn)
      (Filter.Eventually.of_forall fun _ => surjective_finiteIdelePowerClassMap n hn)
  have hqsurj : Function.Surjective q := by
    intro x
    choose v hv using fun i => surjective_finiteIdelePowerClassMap n hn (x i)
    exact ⟨v, funext hv⟩
  let qP : P →* Q :=
    MonoidHom.pi fun i => (idelePowerClassMap n).comp
      (Matrix.GeneralLinearGroup.det.comp
        ((Pi.evalMonoidHom (fun j => AdelicGL K (B.size j)) i).comp (coveredLeviCoordinates p B)))
  have hqδ (v : D) (k : P) (hk : p k = δ v) : qP k = q v := by
    ext i
    have hcoord : coveredLeviCoordinates p B k = finiteDeterminantSection B v :=
      (B.leviEmbedding_injective (Adeles K)) ((leviEmbedding_coveredLeviCoordinates p B k).trans hk)
    change idelePowerClassMap n (Matrix.GeneralLinearGroup.det (coveredLeviCoordinates p B k i)) =
      idelePowerClassMap n (finiteIdelesInclusion K (v i))
    rw [hcoord, determinant_finiteDeterminantSection]
  obtain ⟨O, hO, hsub⟩ := (mem_nhds_subtype _ (1 : P) _).1 hφ
  have hO' : O ∈ 𝓝 (1 : E) := hO
  let W : Set D := δ ⁻¹' (p '' O) ∩ {v | Ht (δ v) < L}
  have hW : W ∈ 𝓝 (1 : D) := by
    apply inter_mem
    · apply hδ.continuousAt.preimage_mem_nhds
      rw [hδone, ← p.map_one]
      exact hp.image_mem_nhds hO'
    · apply ((isOpen_lt ((AdelicMatrixHeight.continuous_height K hr).comp hδ)
        continuous_const).mem_nhds)
      change Ht (δ 1) < L
      rw [hδone]
      exact lt_add_one _
  obtain ⟨U, hUW, hUo, hU1⟩ := mem_nhds_iff.mp hW
  have hqn : q '' U ∈ 𝓝 (1 : Q) := by
    apply (hqopen U hUo).mem_nhds
    exact ⟨1, hU1, funext fun _ => map_one (finiteIdelePowerClassMap n)⟩
  let : CompactSpace (IdelePowerClass K n) :=
    (ideleClassPowerQuotientProfinite_proof K n hn).2.1
  let N (a : Q) := {b | a⁻¹ * b ∈ q '' U}
  have hN (a : Q) : N a ∈ 𝓝 a := by
    have hc : Continuous fun b : Q => a⁻¹ * b := continuous_const.mul continuous_id
    apply hc.continuousAt.preimage_mem_nhds
    rwa [inv_mul_cancel]
  obtain ⟨S, hS⟩ := CompactSpace.elim_nhds_subcover N hN
  have hrep (a : Q) : ∃ t : P, qP t = a ∧ AdelicGL.infinite K r (p t) = 1 := by
    obtain ⟨v, rfl⟩ := hqsurj a
    obtain ⟨t, ht⟩ := hlift v
    exact ⟨t, hqδ v t ht, ht.symm ▸ hδinf v⟩
  choose trep htrep using hrep
  let T := S.image trep
  let M := ∑ t ∈ T, Ht (p t)
  have hHt (x : AdelicGL K r) : 0 ≤ Ht x :=
    (show (0 : ℝ) ≤ 1 by norm_num).trans (AdelicMatrixHeight.one_le_height K r hr x)
  refine ⟨L * M, mul_nonneg hL (Finset.sum_nonneg fun t _ => hHt (p t)), T, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
    exact (htrep a).2
  · intro m
    have hmem : qP m ∈ ⋃ a ∈ S, N a := by rw [hS]; trivial
    obtain ⟨a, ha, v, hv, hav⟩ := Set.mem_iUnion₂.mp hmem
    let t := trep a
    have ht : t ∈ T := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    obtain ⟨hvO, hvL⟩ := hUW hv
    obtain ⟨e, heO, he⟩ : ∃ e ∈ O, p e = δ v := hvO
    let k : P := ⟨e, show p e ∈ B.leviSubgroup (Adeles K) from
      he.symm ▸ ⟨finiteDeterminantSection B v, rfl⟩⟩
    have hk : p k = δ v := he
    have hkinf : AdelicGL.infinite K r (p k) = 1 := hk.symm ▸ hδinf v
    have hkfix : ∀ x, φ (x * k) = φ x := hsub (show k.val ∈ O from heO) hkinf
    let h : P := m * k⁻¹ * t⁻¹
    have hhq : qP h = 1 := by
      have hvq : q v = a⁻¹ * qP m := hav
      simp only [h, t, map_mul, map_inv, hqδ v k hk, hvq, (htrep a).1]
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, inv_inv, mul_inv_cancel]
    have hh : h ∈ coveredLeviRationalPowerSubgroup p B n s hs := by
      apply mem_coveredLeviRationalPowerSubgroup_of_determinants
      intro i
      apply exists_rational_mul_power_of_class_one
      exact congrFun hhq i
    have hkbound : Ht (p k) ≤ L := by rw [hk]; exact le_of_lt hvL
    have htbound : Ht (p t) ≤ M :=
      Finset.single_le_sum (f := fun t : P => Ht (p t)) (fun t _ => hHt (p t)) ht
    refine ⟨t, ht, ⟨h, hh⟩, k, ?_, hkinf, hkfix, ?_⟩
    · dsimp [h]
      group
    · change Ht (p (m * k⁻¹ * t⁻¹)) ≤ _
      simp only [Subgroup.coe_inv, map_mul, map_inv]
      calc
        Ht (p m * (p k)⁻¹ * (p t)⁻¹) ≤ Ht (p m * (p k)⁻¹) * Ht ((p t)⁻¹) :=
          AdelicMatrixHeight.height_mul_le K r hr _ _
        _ ≤ Ht (p m) * Ht ((p k)⁻¹) * Ht ((p t)⁻¹) :=
          mul_le_mul_of_nonneg_right (AdelicMatrixHeight.height_mul_le K r hr _ _) (hHt _)
        _ = (Ht (p k) * Ht (p t)) * Ht (p m) := by
          dsimp [Ht]
          simp only [AdelicMatrixHeight.height_inv]
          ring
        _ ≤ (L * M) * Ht (p m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hkbound htbound (hHt _) hL) (hHt _)

end FiniteRepresentatives

end Langlands.Covering.GenuineAutomorphic
