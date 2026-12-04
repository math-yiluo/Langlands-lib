import Langlands.Shimura.Unitary.KottwitzCayleyChart
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.Global.FiniteCompletionLocalField
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels

/-! # Cayley boxes for tangent bases related by a determinant one matrix

Let `A` be finite-dimensional over `ℚ`, let `x` be a point of the similitude group over the
completion `ℚ_p` whose centralizer subalgebra in `ℚ_p ⊗[ℚ] A` is commutative, let `b` be a basis of the tangent space of its centralizer, and let
`P` be a matrix of determinant one. For every left invariant measure on the centralizer, the Cayley
box of the basis `b P` has the same volume as the Cayley box of `b`, for all sufficiently small
boxes (`exists_measure_cayleyBox_eq_of_det_eq_one`).

The proof writes both boxes as images of lattices in the Cayley chart of `b`
(`exists_isUltrametricGroupChart_cayley`): the box of `b` is the image of `(p^m ℤ_p)^d` and the box
of `b P` the image of `P (p^m ℤ_p)^d`. A smaller ball `(p^(m+k) ℤ_p)^d` lies in both lattices, and
the volume of each image is the volume of the image of the small ball times the index of the small
ball (`IsUltrametricGroupChart.measure_chartImage`). The two indices agree because an additive
Haar measure of `ℚ_p^d` gives both lattices the same volume (`map_linearEquiv_addHaar`). The image
of the small ball is closed, hence measurable, because it is the projection of a closed subset of
the product with a compact ball.
-/

noncomputable section

open NumberField MeasureTheory Topology
open scoped TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.KottwitzLocal

open TraceFormula Langlands.HarmonicAnalysis

variable {E : Type*} {K : Type*} {A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A}

section Generic

/-- The image of a set under a chart relation precomposed with a map is the image of the image
set. -/
theorem chartImage_comp {W W' G : Type*} (R : W → G → Prop) (f : W' → W) (X : Set W') :
    chartImage (fun a g => R (f a) g) X = chartImage R (f '' X) := by
  ext g
  simp only [chartImage, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨a, ha, hag⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, hag⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, hag⟩
    exact ⟨a, ha, hag⟩

/-- A combination of the vectors `∑ i, P i j • b i` is the combination of the `b i` with the
coefficients `P *ᵥ c`. -/
theorem sum_smul_sum_smul {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {d : ℕ}
    (P : Matrix (Fin d) (Fin d) R) (b : Fin d → M) (c : Fin d → R) :
    ∑ j, c j • ∑ i, P i j • b i = ∑ i, (P.mulVec c) i • b i := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

/-- In a topological additive group, a compact subgroup has finitely many cosets of an open
subgroup. -/
theorem finite_quotient_of_isCompact_of_isOpen {W : Type*} [AddCommGroup W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] {X Y : AddSubgroup W} (hX : IsCompact (X : Set W))
    (hY : IsOpen (Y : Set W)) : Finite (X ⧸ Y.addSubgroupOf X) := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  exact AddSubgroup.quotient_finite_of_isOpen _ (AddSubgroup.addSubgroupOf_isOpen X Y hY)

end Generic

section Closed

variable [Module.Finite ℚ A]
variable {S : Type*} [Field S] [Algebra ℚ S] [TopologicalSpace S] [IsTopologicalRing S]
  [T2Space S]

/-- **The Cayley image of a compact set is closed.** Let `A` be finite-dimensional over `ℚ` and
let `S` be a Hausdorff topological field with a `ℚ`-algebra structure. If every coordinate vector
in a compact set `Y` has a Cayley point, then the set of points of the centralizer of `x` that are Cayley points of
coordinate vectors in `Y` is closed. -/
theorem isClosed_chartImage_cayley (x : σ.rationalInvolution.Points S) {d : ℕ}
    (b : Fin d → (S ⊗[ℚ] A) × S) {Y : Set (Fin d → S)} (hY : IsCompact Y)
    (hpt : ∀ a ∈ Y, ∃ g : σ.rationalInvolution.Points S, IsCayleyPoint (∑ i, a i • b i) g) :
    IsClosed (chartImage
      (fun (a : Fin d → S) (g : twistedCentralizer (MonoidHom.id _) x) =>
        IsCayleyPoint (∑ i, a i • b i) (g : σ.rationalInvolution.Points S)) Y) := by
  let : TopologicalSpace (S ⊗[ℚ] A) := moduleTopology S (S ⊗[ℚ] A)
  have : IsModuleTopology S (S ⊗[ℚ] A) := ⟨rfl⟩
  have : IsTopologicalRing (S ⊗[ℚ] A) := IsModuleTopology.isTopologicalRing S _
  have : ContinuousAdd (S ⊗[ℚ] A) := IsModuleTopology.toContinuousAdd S _
  have : ContinuousSMul S (S ⊗[ℚ] A) := IsModuleTopology.toContinuousSMul S _
  let e := (AlgebraInvolution.coordinateEquiv S (Module.Free.chooseBasis ℚ A)).toHomeomorph
  have : T2Space (S ⊗[ℚ] A) := e.isEmbedding.t2Space
  have ha : Continuous (algebraMap S (S ⊗[ℚ] A)) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap S (S ⊗[ℚ] A))
  have hvec : Continuous (fun a : Fin d → S => ∑ i, a i • b i) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hT : Continuous (fun a : Fin d → S => cayleyT (∑ i, a i • b i)) := by
    simp only [cayleyT]
    exact (continuous_const (y := (2 : S)⁻¹)).smul ((continuous_fst.comp hvec).sub
      (ha.comp ((continuous_snd.comp hvec).div_const _)))
  have hS : Continuous (fun a : Fin d → S => cayleyS (∑ i, a i • b i)) := by
    simp only [cayleyS]
    exact continuous_const.add ((continuous_snd.comp hvec).div_const _)
  let G := twistedCentralizer (MonoidHom.id (σ.rationalInvolution.Points S)) x
  have hg1 : Continuous fun g : G =>
      (((g : σ.rationalInvolution.Points S).1.1 : (S ⊗[ℚ] A)ˣ) : S ⊗[ℚ] A) :=
    Units.continuous_val.comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hg2 : Continuous fun g : G => (((g : σ.rationalInvolution.Points S).1.2 : Sˣ) : S) :=
    Units.continuous_val.comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  let C : Set (Y × G) := {q |
    (((q.2 : σ.rationalInvolution.Points S).1.1 : (S ⊗[ℚ] A)ˣ) : S ⊗[ℚ] A) *
        (1 - cayleyT (∑ i, (q.1 : Fin d → S) i • b i)) =
      cayleyS (∑ i, (q.1 : Fin d → S) i • b i) • (1 + cayleyT (∑ i, (q.1 : Fin d → S) i • b i)) ∧
    (((q.2 : σ.rationalInvolution.Points S).1.2 : Sˣ) : S) =
      cayleyS (∑ i, (q.1 : Fin d → S) i • b i) ^ 2}
  have hY1 : Continuous fun q : Y × G => (q.1 : Fin d → S) :=
    continuous_subtype_val.comp continuous_fst
  have hC : IsClosed C := by
    refine IsClosed.inter (isClosed_eq ?_ ?_) (isClosed_eq ?_ ?_)
    · exact (hg1.comp continuous_snd).mul (continuous_const.sub (hT.comp hY1))
    · exact (hS.comp hY1).smul (continuous_const.add (hT.comp hY1))
    · exact hg2.comp continuous_snd
    · exact (hS.comp hY1).pow 2
  have hset : chartImage
      (fun (a : Fin d → S) (g : G) =>
        IsCayleyPoint (∑ i, a i • b i) (g : σ.rationalInvolution.Points S)) Y =
      Prod.snd '' C := by
    ext g
    constructor
    · rintro ⟨a, haY, hag⟩
      exact ⟨(⟨a, haY⟩, g), ⟨hag.rel, hag.mult⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨g', hg'⟩ := hpt q.1 q.1.2
      exact ⟨q.1, q.1.2, hg'.isUnit, hq.1, hq.2⟩
  rw [hset]
  exact isClosedMap_snd_of_compactSpace _ hC

end Closed

section BaseField

variable {p : ℕ} [Fact p.Prime]

variable (p) in
theorem baseField_locallyCompactSpace : LocallyCompactSpace (BaseField p) := by
  let := Global.FiniteCompletion.valuativeRel (rationalPrimePlace p)
  have := Global.FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
  infer_instance

variable (p) in
theorem baseField_properSpace : ProperSpace (BaseField p) := by
  let : NontriviallyNormedField (BaseField p) :=
    Valued.toNontriviallyNormedField (BaseField p) (WithZero (Multiplicative ℤ))
  have := baseField_locallyCompactSpace p
  exact ProperSpace.of_locallyCompactSpace (BaseField p)

attribute [local instance] baseField_properSpace

theorem baseField_norm_le_one_iff (y : BaseField p) :
    ‖y‖ ≤ 1 ↔ y ∈ (rationalPrimePlace p).adicCompletionIntegers ℚ := by
  rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
  exact Valued.toNormedField.norm_le_one_iff

variable (p) in
theorem baseField_natCast_ne_zero : (p : BaseField p) ≠ 0 := by
  rw [← map_natCast (algebraMap ℚ (BaseField p))]
  exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

variable (p) in
theorem baseField_norm_natCast_lt_one : ‖(p : BaseField p)‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff]
  have h := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation
    (K := ℚ) (v := rationalPrimePlace p) (p : 𝓞 ℚ)
  have hlt := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := ℚ)
    (rationalPrimePlace p) (p : 𝓞 ℚ)).mpr (natCast_mem_rationalPrimePlace p)
  rw [← h] at hlt
  convert hlt using 2
  exact (map_natCast (algebraMap (𝓞 ℚ) (BaseField p)) p).symm

variable (p) in
theorem baseField_norm_natCast_pos : 0 < ‖(p : BaseField p)‖ :=
  norm_pos_iff.mpr (baseField_natCast_ne_zero p)

/-- The coordinate vectors `p^m a` with `a` integral are the vectors of norm at most `‖p‖^m`. -/
theorem exists_eq_pow_mul_iff {d : ℕ} (m : ℕ) (c : Fin d → BaseField p) :
    (∃ a : Fin d → (rationalPrimePlace p).adicCompletionIntegers ℚ,
      c = fun i => (p : BaseField p) ^ m * (a i : BaseField p)) ↔
      ‖c‖ ≤ ‖(p : BaseField p)‖ ^ m := by
  have hp0 := baseField_natCast_ne_zero p
  have hq : 0 < ‖(p : BaseField p)‖ ^ m := pow_pos (baseField_norm_natCast_pos p) m
  rw [pi_norm_le_iff_of_nonneg hq.le]
  constructor
  · rintro ⟨a, rfl⟩ i
    rw [norm_mul, norm_pow]
    have h1 : ‖(a i : BaseField p)‖ ≤ 1 := (baseField_norm_le_one_iff _).mpr (a i).2
    calc ‖(p : BaseField p)‖ ^ m * ‖(a i : BaseField p)‖ ≤ ‖(p : BaseField p)‖ ^ m * 1 := by
          gcongr
      _ = _ := mul_one _
  · intro h
    refine ⟨fun i => ⟨c i / (p : BaseField p) ^ m, ?_⟩, ?_⟩
    · rw [← baseField_norm_le_one_iff, norm_div, norm_pow, div_le_one hq]
      exact h i
    · funext i
      rw [mul_div_cancel₀ _ (pow_ne_zero m hp0)]

variable [Module.Finite ℚ A]

/-- The Cayley box of level `m` is the image of the ball of radius `‖p‖^m` in the Cayley chart. -/
theorem cayleyBox_eq_chartImage (x : σ.rationalInvolution.Points (BaseField p)) {d : ℕ}
    (b : Fin d → (BaseField p ⊗[ℚ] A) × BaseField p) (m : ℕ) :
    cayleyBox (p := p) (MonoidHom.id _) x b m =
      chartImage
        (fun (a : Fin d → BaseField p) (g : twistedCentralizer (MonoidHom.id _) x) =>
          IsCayleyPoint (∑ i, a i • b i) (g : σ.rationalInvolution.Points (BaseField p)))
        (Metric.closedBall 0 (‖(p : BaseField p)‖ ^ m)) := by
  ext g
  simp only [cayleyBox, chartImage, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, (exists_eq_pow_mul_iff m _).mp ⟨a, rfl⟩, ha⟩
  · rintro ⟨c, hc, hcg⟩
    obtain ⟨a, rfl⟩ := (exists_eq_pow_mul_iff m c).mpr hc
    exact ⟨a, hcg⟩

/-- The Cayley image of a closed ball of small radius is measurable. -/
theorem measurableSet_chartImage_cayley (x : σ.rationalInvolution.Points (BaseField p)) {d : ℕ}
    (b : Fin d → (BaseField p ⊗[ℚ] A) × BaseField p) {ρ : ℝ}
    (hpt : ∀ a : Fin d → BaseField p, ‖a‖ ≤ ρ →
      ∃ g : σ.rationalInvolution.Points (BaseField p), IsCayleyPoint (∑ i, a i • b i) g) :
    MeasurableSet (chartImage
      (fun (a : Fin d → BaseField p) (g : twistedCentralizer (MonoidHom.id _) x) =>
        IsCayleyPoint (∑ i, a i • b i) (g : σ.rationalInvolution.Points (BaseField p)))
      (Metric.closedBall 0 ρ)) :=
  (isClosed_chartImage_cayley x b (isCompact_closedBall 0 ρ) fun a ha =>
    hpt a (by simpa using ha)).measurableSet

/-- **Lattices of equal volume have equal index.** If an additive subgroup `X₂` of `ℚ_p^d` is the
image of a compact subgroup `X₁` under a linear automorphism of determinant one, then a compact
open subgroup `Y` of both has the same index in both. -/
theorem card_quotient_eq_of_det_eq_one {d : ℕ}
    (T : (Fin d → BaseField p) ≃ₗ[BaseField p] (Fin d → BaseField p))
    (hT : LinearEquiv.det T = 1) {X₁ X₂ Y : AddSubgroup (Fin d → BaseField p)}
    (hX₁ : IsCompact (X₁ : Set (Fin d → BaseField p)))
    (hX₂ : (X₂ : Set (Fin d → BaseField p)) = T '' X₁)
    (hYo : IsOpen (Y : Set (Fin d → BaseField p)))
    (hYc : IsCompact (Y : Set (Fin d → BaseField p))) (hY₁ : Y ≤ X₁) (hY₂ : Y ≤ X₂)
    [Finite (X₁ ⧸ Y.addSubgroupOf X₁)] [Finite (X₂ ⧸ Y.addSubgroupOf X₂)] :
    Nat.card (X₁ ⧸ Y.addSubgroupOf X₁) = Nat.card (X₂ ⧸ Y.addSubgroupOf X₂) := by
  borelize (Fin d → BaseField p)
  let := Global.FiniteCompletion.valuativeRel (rationalPrimePlace p)
  have := Global.FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
  let ν : Measure (Fin d → BaseField p) := Measure.addHaar
  have hYm : MeasurableSet (Y : Set (Fin d → BaseField p)) := hYc.isClosed.measurableSet
  have h1 := measure_addSubgroup_eq_card_mul ν hY₁ hYm
  have h2 := measure_addSubgroup_eq_card_mul ν hY₂ hYm
  have hdet : LinearEquiv.det T.symm = 1 := by
    rw [show T.symm = T⁻¹ from rfl, map_inv, hT, inv_one]
  have hmap := map_linearEquiv_addHaar ν T.symm
  rw [hdet, map_one, inv_one, one_smul] at hmap
  have hcont : Continuous T.symm :=
    IsModuleTopology.continuous_of_linearMap T.symm.toLinearMap
  have h12 : ν (X₂ : Set (Fin d → BaseField p)) = ν (X₁ : Set (Fin d → BaseField p)) := by
    rw [hX₂, LinearEquiv.image_eq_preimage_symm, ← Measure.map_apply hcont.measurable
      hX₁.isClosed.measurableSet, hmap]
  have hY0 : ν (Y : Set (Fin d → BaseField p)) ≠ 0 :=
    (hYo.measure_pos ν ⟨0, Y.zero_mem⟩).ne'
  have hYt : ν (Y : Set (Fin d → BaseField p)) ≠ ⊤ := hYc.measure_lt_top.ne
  rw [h1, h2, ENNReal.mul_left_inj hY0 hYt] at h12
  exact_mod_cast h12.symm

/-- The chart of Cayley coordinates in a tangent basis at a point with commutative centralizer
subalgebra, over `ℚ_p`, for `A` finite-dimensional over `ℚ`. -/
theorem exists_isUltrametricGroupChart_cayley_base
    (x : σ.rationalInvolution.Points (BaseField p))
    (hcomm : ∀ a ∈ Subalgebra.centralizer (BaseField p) {(x.1.1 : BaseField p ⊗[ℚ] A)},
      ∀ b ∈ Subalgebra.centralizer (BaseField p) {(x.1.1 : BaseField p ⊗[ℚ] A)}, Commute a b)
    {d : ℕ} {b : Fin d → (BaseField p ⊗[ℚ] A) × BaseField p}
    (hb : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ (BaseField p)) x b) :
    ∃ r > 0, IsUltrametricGroupChart
      (fun (a : Fin d → BaseField p) (g : twistedCentralizer (MonoidHom.id _) x) =>
        IsCayleyPoint (∑ i, a i • b i) (g : σ.rationalInvolution.Points (BaseField p))) r := by
  let : NontriviallyNormedField (BaseField p) :=
    Valued.toNontriviallyNormedField (BaseField p) (WithZero (Multiplicative ℤ))
  obtain ⟨htan, huniq⟩ := hb
  have hspan : ∀ z, IsCentralizerTangent (AlgHom.id ℚ (BaseField p)) x z →
      ∃ a : Fin d → BaseField p, z = ∑ i, a i • b i := fun z hz => (huniq z hz).exists
  have h0 : IsCentralizerTangent (AlgHom.id ℚ (BaseField p)) x 0 := by
    simpa using isCentralizerTangent_id_sum Finset.univ htan (0 : Fin d → BaseField p)
  have hinj : ∀ a : Fin d → BaseField p, ∑ i, a i • b i = 0 → a = 0 := by
    intro a ha
    exact (huniq 0 h0).unique ha.symm (by simp)
  exact exists_isUltrametricGroupChart_cayley x hcomm b htan hspan hinj

/-- **Cayley boxes of a determinant one change of basis.** Let `A` be finite-dimensional over
`ℚ`, and let `x` be a point over `ℚ_p` whose centralizer subalgebra in `ℚ_p ⊗[ℚ] A` is
commutative, `b` a basis of the tangent space of its centralizer and
`P` a matrix of determinant one. Every left invariant measure on the centralizer gives the Cayley
boxes of the basis `j ↦ ∑ i, P i j • b i` and of `b` the same volume at all sufficiently high
levels. -/
theorem exists_measure_cayleyBox_eq_of_det_eq_one
    (x : σ.rationalInvolution.Points (BaseField p))
    (hcomm : ∀ a ∈ Subalgebra.centralizer (BaseField p) {(x.1.1 : BaseField p ⊗[ℚ] A)},
      ∀ b ∈ Subalgebra.centralizer (BaseField p) {(x.1.1 : BaseField p ⊗[ℚ] A)}, Commute a b)
    {d : ℕ} {b : Fin d → (BaseField p ⊗[ℚ] A) × BaseField p}
    (hb : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ (BaseField p)) x b)
    (P : Matrix (Fin d) (Fin d) (BaseField p)) (hP : P.det = 1)
    (μ : Measure (twistedCentralizer (MonoidHom.id (σ.rationalInvolution.Points (BaseField p))) x))
    [μ.IsMulLeftInvariant] :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      μ (cayleyBox (p := p) (MonoidHom.id _) x (fun j => ∑ i, P i j • b i) m) =
        μ (cayleyBox (p := p) (MonoidHom.id _) x b m) := by
  classical
  obtain ⟨r, hr, hR⟩ := exists_isUltrametricGroupChart_cayley_base x hcomm hb
  set R := fun (a : Fin d → BaseField p) (g : twistedCentralizer (MonoidHom.id _) x) =>
    IsCayleyPoint (∑ i, a i • b i) (g : σ.rationalInvolution.Points (BaseField p)) with hR_def
  set q := ‖(p : BaseField p)‖ with hq_def
  have hq0 : 0 < q := baseField_norm_natCast_pos p
  have hq1 : q < 1 := baseField_norm_natCast_lt_one p
  -- the linear automorphism of the coordinates given by `P`
  have hPu : IsUnit P.det := by rw [hP]; exact isUnit_one
  let T : (Fin d → BaseField p) ≃ₗ[BaseField p] (Fin d → BaseField p) :=
    P.toLinearEquiv' (P.invertibleOfIsUnitDet hPu)
  have hTapp : ∀ c, T c = P.mulVec c := fun c => by
    change Matrix.toLin' P c = _
    rw [Matrix.toLin'_apply]
  have hTdet : LinearEquiv.det T = 1 := by
    refine Units.ext ?_
    rw [LinearEquiv.coe_det, Units.val_one]
    change LinearMap.det (Matrix.toLin' P) = 1
    rw [LinearMap.det_toLin', hP]
  have hTc : Continuous T := IsModuleTopology.continuous_of_linearMap T.toLinearMap
  -- operator bounds
  obtain ⟨C₁, hC₁0, hC₁⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ c, ‖T c‖ ≤ C * ‖c‖ := by
    let : NontriviallyNormedField (BaseField p) :=
      Valued.toNontriviallyNormedField (BaseField p) (WithZero (Multiplicative ℤ))
    let Tc := LinearMap.toContinuousLinearMap T.toLinearMap
    exact ⟨‖Tc‖, ContinuousLinearMap.opNorm_nonneg _, fun c => Tc.le_opNorm c⟩
  obtain ⟨C₂, hC₂0, hC₂⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ c, ‖T.symm c‖ ≤ C * ‖c‖ := by
    let : NontriviallyNormedField (BaseField p) :=
      Valued.toNontriviallyNormedField (BaseField p) (WithZero (Multiplicative ℤ))
    let Tc := LinearMap.toContinuousLinearMap T.symm.toLinearMap
    exact ⟨‖Tc‖, ContinuousLinearMap.opNorm_nonneg _, fun c => Tc.le_opNorm c⟩
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (div_pos hr (by linarith : (0 : ℝ) < C₁ + 1)) hq1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (C₂ + 1)) hq1
  refine ⟨m₀, fun m hm => ?_⟩
  have hqm : q ^ m ≤ q ^ m₀ := pow_le_pow_of_le_one hq0.le hq1.le hm
  have hqm0 : 0 < q ^ m := pow_pos hq0 m
  have hqmk0 : 0 < q ^ (m + k) := pow_pos hq0 (m + k)
  have hrad : (C₁ + 1) * q ^ m ≤ r := by
    have h := (lt_div_iff₀ (by linarith : (0 : ℝ) < C₁ + 1)).mp (hqm.trans_lt hm₀)
    linarith
  have hkb : C₂ * q ^ k ≤ 1 := by
    have h := (lt_div_iff₀ (by linarith : (0 : ℝ) < C₂ + 1)).mp hk
    have := pow_nonneg hq0.le k
    nlinarith
  -- the lattices
  let ball : ∀ ρ : ℝ, 0 < ρ → AddSubgroup (Fin d → BaseField p) := fun ρ hρ =>
    (IsUltrametricDist.closedBall_openAddSubgroup (Fin d → BaseField p) hρ).toAddSubgroup
  have hball : ∀ (ρ : ℝ) (hρ : 0 < ρ) (a : Fin d → BaseField p), a ∈ ball ρ hρ ↔ ‖a‖ ≤ ρ :=
    fun ρ hρ a => mem_closedBall_zero_iff
  have hballset : ∀ (ρ : ℝ) (hρ : 0 < ρ),
      (ball ρ hρ : Set (Fin d → BaseField p)) = Metric.closedBall 0 ρ := fun _ _ => rfl
  let X₁ := ball (q ^ m) hqm0
  let Y := ball (q ^ (m + k)) hqmk0
  let X₂ := X₁.map T.toLinearMap.toAddMonoidHom
  have hX₂set : (X₂ : Set (Fin d → BaseField p)) = T '' X₁ := AddSubgroup.coe_map _ _
  have hX₁r : ∀ a ∈ X₁, ‖a‖ ≤ r := fun a ha => by
    have ha' := (hball _ _ a).mp ha
    calc ‖a‖ ≤ q ^ m := ha'
      _ ≤ (C₁ + 1) * q ^ m := by nlinarith
      _ ≤ r := hrad
  have hX₂r : ∀ a ∈ X₂, ‖a‖ ≤ r := by
    rintro _ ⟨c, hc, rfl⟩
    have hc' := (hball _ _ c).mp hc
    calc ‖T c‖ ≤ C₁ * ‖c‖ := hC₁ c
      _ ≤ C₁ * q ^ m := by gcongr
      _ ≤ (C₁ + 1) * q ^ m := by nlinarith
      _ ≤ r := hrad
  have hYX₁ : Y ≤ X₁ := fun a ha =>
    (hball _ _ a).mpr (((hball _ _ a).mp ha).trans
      (pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_add_right m k)))
  have hYX₂ : Y ≤ X₂ := fun a ha => by
    refine ⟨T.symm a, (hball _ _ _).mpr ?_, T.apply_symm_apply a⟩
    have ha' := (hball _ _ a).mp ha
    calc ‖T.symm a‖ ≤ C₂ * ‖a‖ := hC₂ a
      _ ≤ C₂ * q ^ (m + k) := by gcongr
      _ = (C₂ * q ^ k) * q ^ m := by ring
      _ ≤ 1 * q ^ m := by gcongr
      _ = q ^ m := one_mul _
  have hYmem : ∀ a, a ∈ Y ↔ ‖a‖ ≤ q ^ (m + k) := hball _ _
  have hX₁c : IsCompact (X₁ : Set (Fin d → BaseField p)) := isCompact_closedBall 0 _
  have hX₂c : IsCompact (X₂ : Set (Fin d → BaseField p)) := by
    rw [hX₂set]
    exact hX₁c.image hTc
  have hYc : IsCompact (Y : Set (Fin d → BaseField p)) := isCompact_closedBall 0 _
  have hYo : IsOpen (Y : Set (Fin d → BaseField p)) :=
    (IsUltrametricDist.closedBall_openAddSubgroup (Fin d → BaseField p) hqmk0).isOpen
  have := finite_quotient_of_isCompact_of_isOpen hX₁c hYo
  have := finite_quotient_of_isCompact_of_isOpen hX₂c hYo
  have hYr : q ^ (m + k) ≤ r := by
    have h1 := pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_add_right m k)
    nlinarith
  have hmeas : MeasurableSet (chartImage R (Y : Set (Fin d → BaseField p))) := by
    rw [hballset]
    refine measurableSet_chartImage_cayley x b fun a ha => ?_
    obtain ⟨g, hg⟩ := hR.exists_point a (ha.trans hYr)
    exact ⟨g, hg⟩
  have hbox₁ : cayleyBox (p := p) (MonoidHom.id _) x b m = chartImage R (X₁ : Set _) :=
    cayleyBox_eq_chartImage x b m
  have hbox₂ : cayleyBox (p := p) (MonoidHom.id _) x (fun j => ∑ i, P i j • b i) m =
      chartImage R (X₂ : Set _) := by
    rw [cayleyBox_eq_chartImage, hX₂set, ← chartImage_comp]
    congr 1
    funext a g
    simp only [hR_def, hTapp, sum_smul_sum_smul]
  rw [hbox₁, hbox₂, hR.measure_chartImage μ hX₂r hYX₂ hYmem hmeas,
    hR.measure_chartImage μ hX₁r hYX₁ hYmem hmeas,
    card_quotient_eq_of_det_eq_one T hTdet hX₁c hX₂set hYo hYc hYX₁ hYX₂]

end BaseField

end Langlands.Shimura.KottwitzLocal
