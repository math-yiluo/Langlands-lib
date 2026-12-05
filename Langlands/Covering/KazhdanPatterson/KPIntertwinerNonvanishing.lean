import Langlands.Covering.KazhdanPatterson.KPScalarIntertwiner
import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningStatement
import Langlands.Covering.KazhdanPatterson.KPIntertwiningCompositionProof
import Langlands.Covering.KazhdanPatterson.CoverPrincipalIwahori

/-! # Nonvanishing of standard genuine intertwining operators -/

noncomputable section

open scoped NNReal ENNReal
open MeasureTheory

namespace Langlands.GeneralLinear.BlockShape

variable {n : ℕ} (B : BlockShape n) (R : Type*) [CommRing R]

/-- The opposite block radical meets the upper block parabolic trivially. -/
theorem eq_one_of_mem_oppositeUnipotentSubgroup_of_mem_parabolic {g : GeneralLinear n R}
    (hl : g ∈ B.oppositeUnipotentSubgroup R) (hp : g ∈ B.parabolic R) : g = 1 := by
  rw [B.mem_oppositeUnipotentSubgroup_iff, B.mem_oppositeParabolic_iff] at hl
  rw [B.mem_parabolic_iff] at hp
  obtain ⟨hl, hD⟩ := hl
  apply Units.ext
  ext r t
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective r
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective t
  change g (B.index i a) (B.index j b) =
    (1 : Matrix (Fin n) (Fin n) R) (B.index i a) (B.index j b)
  rcases lt_trichotomy i j with h | rfl | h
  · rw [hl i j a b h, Matrix.one_apply_ne]
    intro he
    exact (ne_of_lt h) (congrArg Sigma.fst
      (B.indexEquiv.injective (show B.indexEquiv ⟨i, a⟩ = B.indexEquiv ⟨j, b⟩ from he)))
  · rw [hD i a b]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab, Matrix.one_apply_ne ((B.index i).injective.ne hab)]
  · rw [hp i j a b h, Matrix.one_apply_ne]
    intro he
    exact (ne_of_lt h) (congrArg Sigma.fst
      (B.indexEquiv.injective (show B.indexEquiv ⟨i, a⟩ = B.indexEquiv ⟨j, b⟩ from he))).symm

end Langlands.GeneralLinear.BlockShape

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation permutationInversions permutationInversionCount
  InversionRoot inversionCoordinates)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open Plancherel (finiteLaurentEvaluation finiteLaurent_eq_zero_of_eval_on_open)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

section TestVector

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

/-- The lifted upper triangular parabolic meets the canonically split lower unipotent group
trivially. -/
theorem eq_one_of_mem_kpParabolic_of_mem_kpLowerSection {x : σ.Extension}
    (hP : x ∈ @ClosedSemidirect.Triple.P σ.Extension _ D.topology
      (kpParabolicTriple σ D hn (BlockShape.singletons (s + 1))))
    (hL : x ∈ (kpLowerSection σ hn).range) : x = 1 := by
  obtain ⟨v, rfl⟩ := hL
  change projection σ (kpOppositeRadicalSection σ hn (BlockShape.singletons (s + 1)) v) ∈
    (BlockShape.singletons (s + 1)).parabolic F at hP
  rw [projection_kpOppositeRadicalSection] at hP
  have h := (BlockShape.singletons (s + 1)).eq_one_of_mem_oppositeUnipotentSubgroup_of_mem_parabolic
    F v.property hP
  rw [show v = 1 from Subtype.ext h, map_one]

/-- Test vectors supported near the identity of the big cell. In every identity
neighbourhood `O` there is a compact open subgroup `K` and a vector whose scalar value on the
canonically split lower unipotent group is a nonzero constant on `K` and vanishes off `K`. -/
theorem KPPrincipalSeriesCharacter.exists_lowerTestVector (P : KPPrincipalSeriesCharacter σ D ε)
    (O : Set σ.Extension) (hO : @IsOpen _ D.topology O) (h1 : (1 : σ.Extension) ∈ O) :
    ∃ (K : @OpenSubgroup σ.Extension _ D.topology)
      (f : letI := D.topology; (P.principalSeries hn).obj) (c : ℂ),
      c ≠ 0 ∧ @IsCompact _ D.topology (K : Set σ.Extension) ∧ (K : Set σ.Extension) ⊆ O ∧
      ∀ v ∈ (kpLowerSection σ hn).range,
        (v ∈ (K : Set σ.Extension) → P.scalarValue hn f v = c) ∧
        (v ∉ (K : Set σ.Extension) → P.scalarValue hn f v = 0) := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let T := kpParabolicTriple σ D hn (BlockShape.singletons (s + 1))
  obtain ⟨f₀, y₀, hy₀⟩ := P.exists_scalarValue_ne_zero hn
  let f₁ := (P.principalSeries hn).obj.representation y₀ f₀
  have hf₁ : P.scalarValue hn f₁ 1 ≠ 0 := by
    rw [P.scalarValue_action hn y₀ 1 f₀, one_mul]
    exact hy₀
  obtain ⟨K₀, hK₀⟩ := P.scalarValue_exists_openSubgroup hn f₁
  obtain ⟨d, -, K, hKc, hKO, -, hfac⟩ := exists_kpPrincipalIwahoriSubgroup σ D hn
    (BlockShape.singletons (s + 1)) (O ∩ (K₀ : Set σ.Extension)) (hO.inter K₀.isOpen)
    ⟨h1, K₀.one_mem⟩
  let C : Set σ.Extension := {x | ∃ p ∈ T.P, ∃ k ∈ K, x = p * k}
  have hC (p : σ.Extension) (hp : p ∈ T.P) (x : σ.Extension) : p * x ∈ C ↔ x ∈ C := by
    constructor
    · rintro ⟨q, hq, k, hk, he⟩
      exact ⟨p⁻¹ * q, T.P.mul_mem (T.P.inv_mem hp) hq, k, hk, by
        rw [mul_assoc, ← he]; group⟩
    · rintro ⟨q, hq, k, hk, rfl⟩
      exact ⟨p * q, T.P.mul_mem hp hq, k, hk, by group⟩
  have hCK (x : σ.Extension) (k : σ.Extension) (hk : k ∈ K) : x * k ∈ C ↔ x ∈ C := by
    constructor
    · rintro ⟨q, hq, k', hk', he⟩
      exact ⟨q, hq, k' * k⁻¹, K.mul_mem hk' (K.inv_mem hk), by
        rw [← mul_assoc, ← he]; group⟩
    · rintro ⟨q, hq, k', hk', rfl⟩
      exact ⟨q, hq, k' * k, K.mul_mem hk' hk, by group⟩
  let S : σ.Extension → ℂ := fun x => if x ∈ C then P.scalarValue hn f₁ x else 0
  obtain ⟨f, hf⟩ := P.exists_scalarValue_eq hn S
    (fun u hu y => by
      simp only [S, hC u (T.U_le_P hu) y, P.scalarValue_unipotent_mul hn f₁ hu y])
    (fun a y => by
      have ha : ((a : leviPreimage (BlockShape.singletons (s + 1)) σ) : σ.Extension) ∈ T.P :=
        T.M_le_P (a : leviPreimage (BlockShape.singletons (s + 1)) σ).property
      simp only [S, hC _ ha y, KPPrincipalSeriesCharacter.scalarValue_mul hn P f₁ a y]
      split_ifs <;> simp)
    (K ⊓ K₀) (fun k y => by
      have hk : (k : σ.Extension) ∈ K := (k.property : (k : σ.Extension) ∈ (K ⊓ K₀ : OpenSubgroup _)).1
      have hk₀ : (k : σ.Extension) ∈ K₀ := (k.property : (k : σ.Extension) ∈ (K ⊓ K₀ : OpenSubgroup _)).2
      simp only [S, hCK y k hk, hK₀ ⟨k, hk₀⟩ y])
  refine ⟨K, f, P.scalarValue hn f₁ 1, hf₁, hKc, fun x hx => (hKO hx).1, ?_⟩
  intro v hv
  constructor
  · intro hvK
    rw [hf]
    have hvC : v ∈ C := ⟨1, T.P.one_mem, v, hvK, by rw [one_mul]⟩
    simp only [S, hvC, ite_true]
    have := hK₀ ⟨v, (hKO hvK).2⟩ 1
    simpa only [one_mul] using this
  · intro hvK
    rw [hf]
    have hvC : v ∉ C := by
      rintro ⟨p, hp, k, hk, rfl⟩
      obtain ⟨p', x, hx, hk'⟩ := hfac ⟨k, hk⟩
      have hpp : p * p'.val ∈ T.P := T.P.mul_mem hp p'.property
      have hL : p * p'.val ∈ (kpLowerSection σ hn).range := by
        have he : p * p'.val = p * k * (kpOppositeRadicalSection σ hn (BlockShape.singletons (s + 1)) x)⁻¹ := by
          have hk'' : k = p'.val *
              kpOppositeRadicalSection σ hn (BlockShape.singletons (s + 1)) x := hk'
          rw [hk'']
          group
        rw [he]
        exact (kpLowerSection σ hn).range.mul_mem hv ((kpLowerSection σ hn).range.inv_mem ⟨x, rfl⟩)
      have h1 := eq_one_of_mem_kpParabolic_of_mem_kpLowerSection hn hpp hL
      apply hvK
      have hk'' : (k : σ.Extension) = p'.val * kpOppositeRadicalSection σ hn (BlockShape.singletons (s + 1)) x := hk'
      rw [hk'', ← mul_assoc, h1, one_mul]
      exact hx
    simp only [S, hvC, ite_false]

end TestVector

section Convergent

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

/-- Conjugating the lifted intertwining subgroup of `g` by `g` lands in the canonically split
lower unipotent group. -/
theorem inv_mul_mul_mem_kpLowerSection_range {g : σ.Extension}
    (a : kpIntertwiningSubgroup σ D hn g) : g⁻¹ * a.val * g ∈ (kpLowerSection σ hn).range := by
  have h : g⁻¹ * a.val * g⁻¹⁻¹ ∈ (kpLowerSection σ hn).range := a.property.2
  rwa [inv_inv] at h

/-- An absolutely convergent standard intertwining integral for a Haar measure is a nonzero
operator: on a test vector supported near the identity of the big cell, its value at `g` is
the integral of a nonzero constant over a nonempty open set of finite measure. -/
theorem HasKPIntertwiningIntegral.ne_zero {P : KPPrincipalSeriesCharacter σ D ε}
    {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    {hg : projection σ g = GeneralLinear.permutation (s + 1) F w}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    (hμ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g; μ.IsHaarMeasure)
    {I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (hI : HasKPIntertwiningIntegral hn P hg μ I) : I ≠ 0 := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let E := kpIntertwiningSubgroup σ D hn g
  let : MeasurableSpace E := kpIntertwiningBorel σ D hn g
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨K, f, c, hc, -, -, hf⟩ := P.exists_lowerTestVector hn Set.univ isOpen_univ trivial
  let A : Set E := {a | g⁻¹ * a.val * g ∈ (K : Set σ.Extension)}
  have hAo : IsOpen A :=
    K.isOpen.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have hA1 : (1 : E) ∈ A := by
    change g⁻¹ * 1 * g ∈ (K : Set σ.Extension)
    rw [mul_one, inv_mul_cancel]
    exact K.one_mem
  have hint : (fun a : E => P.scalarValue hn f (g⁻¹ * a.val * g)) = A.indicator (fun _ => c) := by
    funext a
    by_cases ha : a ∈ A
    · simp only [Set.indicator, ha, ite_true]
      exact (hf _ (inv_mul_mul_mem_kpLowerSection_range hn a)).1 ha
    · simp only [Set.indicator, ha, ite_false]
      exact (hf _ (inv_mul_mul_mem_kpLowerSection_range hn a)).2 ha
  obtain ⟨hi, hv⟩ := hI f g
  simp only at hi hv
  rw [hint] at hi hv
  have hAm : MeasurableSet A := hAo.measurableSet
  have hfin : μ A < ⊤ := by
    rw [integrable_indicator_iff hAm, integrableOn_const_iff] at hi
    rcases hi with h | h
    · exact absurd (enorm_eq_zero.mp h) hc
    · exact h
  have hpos : 0 < μ A := hAo.measure_pos μ ⟨1, hA1⟩
  rw [integral_indicator_const _ hAm] at hv
  intro h0
  have hzero : (P.weylTwist hg).scalarValue hn (I f) g = 0 := by
    rw [h0]
    rfl
  rw [hzero] at hv
  have hreal : μ.real A ≠ 0 := (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  exact (smul_ne_zero hreal hc) hv.symm

end Convergent

section Regularized

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The Iwasawa multiplier of an unramified twist is trivial on the preimage of the integral
points. -/
theorem kpUnramifiedMultiplier_eq_one_of_integral (z : Fin (s + 1) → ℂˣ) {k : σ.Extension}
    (hk : projection σ k ∈ Conductor.integralSubgroup (ValuativeRel.valuation F).integer s) :
    kpUnramifiedMultiplier hϖ z k = 1 := by
  have ht : GeneralLinear.Iwasawa.torus ϖ (0 : Fin (s + 1) → ℤ) = 1 := by
    rw [GeneralLinear.Iwasawa.torus]
    have h1 : (fun i : Fin (s + 1) => ϖ ^ (0 : Fin (s + 1) → ℤ) i) = 1 := by
      funext i
      simp
    rw [h1, map_one]
  have he : GeneralLinear.Iwasawa.exponent hϖ (projection σ k) = 0 :=
    GeneralLinear.Iwasawa.exponent_eq hϖ (one_mem _) hk (by rw [ht, one_mul, one_mul])
  rw [kpUnramifiedMultiplier, kpUnramifiedIwasawaMultiplier, he]
  simp

/-- Scalar multiples of intertwiners act on scalar values by multiplication. -/
theorem scalarValue_smul_intertwiner {P Q : KPPrincipalSeriesCharacter σ D ε} (a : ℂ)
    (I : KPPrincipalSeriesIntertwiner hn P Q) (f : letI := D.topology; (P.principalSeries hn).obj)
    (x : σ.Extension) : Q.scalarValue hn ((a • I) f) x = a * Q.scalarValue hn (I f) x :=
  rfl

private theorem scalarValue_eqRec_weylTwist {P Q : KPPrincipalSeriesCharacter σ D ε} (e : Q = P)
    {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F w)
    (J : KPPrincipalSeriesIntertwiner hn Q (Q.weylTwist hg))
    (f : letI := D.topology; (P.principalSeries hn).obj)
    (f' : letI := D.topology; (Q.principalSeries hn).obj)
    (hf : ∀ x, Q.scalarValue hn f' x = P.scalarValue hn f x) (x : σ.Extension) :
    (P.weylTwist hg).scalarValue hn
        ((Eq.ndrec (motive := fun Q => KPPrincipalSeriesIntertwiner hn Q (Q.weylTwist hg)) J e) f) x =
      (Q.weylTwist hg).scalarValue hn (J f') x := by
  subst e
  have h : f' = f := Q.scalarValue_injective hn (funext hf)
  subst h
  rfl

/-- The specialization of a family at the identity parameter has the scalar values of the
member at `1` on the section of the same vector. -/
theorem kpUnramifiedIntertwinerAtOne_scalarValue (P : KPPrincipalSeriesCharacter σ D ε)
    {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F w)
    (R : KPUnramifiedIntertwinerFamily hϖ hn P hg)
    (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) :
    (P.weylTwist hg).scalarValue hn (kpUnramifiedIntertwinerAtOne hϖ hn P hg R f) x =
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P 1).weylTwist hg).scalarValue
        hn (R 1 (P.unramifiedSectionEquiv hϖ hn 1 f)) x :=
  scalarValue_eqRec_weylTwist hn (P.unramifiedTwist_one hϖ) hg (R 1) f _ (fun y => by
    rw [P.unramifiedSectionEquiv_scalarValue hϖ hn 1 f y]
    simp [kpUnramifiedMultiplier, kpUnramifiedIwasawaMultiplier]) x

/-- Values of a pole-cleared standard operator on test vectors supported near the identity of
the big cell. Let `f` have scalar value `c₀` on `K` and `0` off `K` along the lower unipotent
group, where `K` lies over integral matrices, and let `y` be a point all of whose integrand
points `g⁻¹ b y` lie in the lower unipotent group. Then the integrand in the convergence chamber
is independent of the unramified parameter, and Laurent continuation gives the value at `y` as
the regularizing factor at the original data times `c₀` times the measure of
`{b | g⁻¹ b y ∈ K}`, which is finite. -/
theorem IsKPRegularizedIntertwinerAt.scalarValue_eq_of_lower [NeZero n]
    {P : KPPrincipalSeriesCharacter σ D ε} {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    {hg : projection σ g = GeneralLinear.permutation (s + 1) F w}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    {J : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (hJ : IsKPRegularizedIntertwinerAt hϖ hn P H c hA hσ hg μ J)
    {K : @OpenSubgroup σ.Extension _ D.topology}
    (hK : ∀ k ∈ (K : Set σ.Extension),
      projection σ k ∈ Conductor.integralSubgroup (ValuativeRel.valuation F).integer s)
    {f : letI := D.topology; (P.principalSeries hn).obj} {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hf : ∀ v ∈ (kpLowerSection σ hn).range,
      (v ∈ (K : Set σ.Extension) → P.scalarValue hn f v = c₀) ∧
        (v ∉ (K : Set σ.Extension) → P.scalarValue hn f v = 0))
    {y : σ.Extension}
    (hy : ∀ b : kpIntertwiningSubgroup σ D hn g, g⁻¹ * b.val * y ∈ (kpLowerSection σ hn).range) :
    μ {b | g⁻¹ * b.val * y ∈ (K : Set σ.Extension)} < ⊤ ∧
      (P.weylTwist hg).scalarValue hn (J f) y =
        kpIntertwiningRegularizingFactor ϖ w (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter) *
          (μ.real {b | g⁻¹ * b.val * y ∈ (K : Set σ.Extension)} * c₀) := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let E := kpIntertwiningSubgroup σ D hn g
  let : MeasurableSpace E := kpIntertwiningBorel σ D hn g
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨R, hR, rfl⟩ := hJ
  let A : Set E := {b | g⁻¹ * b.val * y ∈ (K : Set σ.Extension)}
  have hAo : IsOpen A :=
    K.isOpen.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have hAm : MeasurableSet A := hAo.measurableSet
  have htw (z : Fin (s + 1) → ℂˣ) :
      (fun b : E => (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).scalarValue
          hn (P.unramifiedSectionEquiv hϖ hn z f) (g⁻¹ * b.val * y)) =
        A.indicator (fun _ => c₀) := by
    funext b
    rw [P.unramifiedSectionEquiv_scalarValue hϖ hn z f]
    by_cases hb : b ∈ A
    · simp only [Set.indicator, hb, ite_true]
      rw [kpUnramifiedMultiplier_eq_one_of_integral hϖ z (hK _ hb), Units.val_one, one_mul]
      exact (hf _ (hy b)).1 hb
    · simp only [Set.indicator, hb, ite_false]
      rw [(hf _ (hy b)).2 hb, mul_zero]
  let Ch := kpUnramifiedConvergenceChamber hϖ P H c hA hσ w
  have hCho : IsOpen Ch := isOpen_kpUnramifiedConvergenceChamber hϖ P H c hA hσ w
  have hChn : Ch.Nonempty :=
    kpUnramifiedConvergenceChamber_nonempty hϖ P H c hA hσ w (NeZero.ne n)
  let χ := kpRootPowerCharacter σ H c n hA hσ P.centralCharacter
  let Q := kpRegularizingPolynomial n ϖ w χ
  have hQ (z : Fin (s + 1) → ℂˣ) : finiteLaurentEvaluation z Q =
      kpIntertwiningRegularizingFactor ϖ w (kpUnramifiedRootCharacters hϖ P H c hA hσ z) := by
    rw [kpRegularizingPolynomial_eval hϖ]
    congr 1
    funext i j
    exact (kpRootPowerCharacter_unramifiedTwist hϖ σ H c hA hσ P z i j).symm
  have hQ1 : finiteLaurentEvaluation 1 Q = kpIntertwiningRegularizingFactor ϖ w χ := by
    rw [kpRegularizingPolynomial_eval hϖ]
    congr 1
    funext i j
    apply MonoidHom.ext
    intro a
    simp
  have hch (z : Fin (s + 1) → ℂˣ) (hz : z ∈ Ch) : μ A < ⊤ ∧
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).weylTwist hg).scalarValue
          hn (R z (P.unramifiedSectionEquiv hϖ hn z f)) y =
        finiteLaurentEvaluation z Q * (μ.real A * c₀) := by
    obtain ⟨I, hI, hRI⟩ := hR.2 z hz
    obtain ⟨hi, hv⟩ := hI (P.unramifiedSectionEquiv hϖ hn z f) y
    simp only at hi hv
    rw [htw z] at hi hv
    refine ⟨?_, ?_⟩
    · rw [integrable_indicator_iff hAm, integrableOn_const_iff] at hi
      rcases hi with h | h
      · exact absurd (enorm_eq_zero.mp h) hc₀
      · exact h
    · rw [hRI, scalarValue_smul_intertwiner, hQ z, hv, integral_indicator_const _ hAm,
        Complex.real_smul]
  obtain ⟨p, hp⟩ := hR.1 f y
  have hpeq : p = (μ.real A * c₀) • Q := by
    have h0 := finiteLaurent_eq_zero_of_eval_on_open (p - (μ.real A * c₀) • Q) hCho hChn
      (fun z hz => by
        rw [map_sub, map_smul, ← hp z, (hch z hz).2, smul_eq_mul, mul_comm, sub_self])
    exact sub_eq_zero.mp h0
  refine ⟨(hch _ hChn.some_mem).1, ?_⟩
  rw [kpUnramifiedIntertwinerAtOne_scalarValue hϖ hn P hg R f y, hp 1, hpeq, map_smul, hQ1,
    smul_eq_mul, mul_comm]

/-- A pole-cleared standard operator whose regularizing factor at the original data is
nonzero is a nonzero operator. -/
theorem IsKPRegularizedIntertwinerAt.ne_zero
    {P : KPPrincipalSeriesCharacter σ D ε} {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    {hg : projection σ g = GeneralLinear.permutation (s + 1) F w}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    (hμ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g; μ.IsHaarMeasure)
    {J : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (hJ : IsKPRegularizedIntertwinerAt hϖ hn P H c hA hσ hg μ J)
    (hE : kpIntertwiningRegularizingFactor ϖ w
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter) ≠ 0) :
    J ≠ 0 := by
  classical
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let E := kpIntertwiningSubgroup σ D hn g
  let : MeasurableSpace E := kpIntertwiningBorel σ D hn g
  have : BorelSpace E := ⟨rfl⟩
  let O : Set σ.Extension := projection σ ⁻¹'
    (Conductor.UnramifiedPrincipalSeries.integralOpenSubgroup (F := F) s : Set _)
  have hO : IsOpen O :=
    (Conductor.UnramifiedPrincipalSeries.integralOpenSubgroup (F := F) s).isOpen.preimage
      D.continuous_projection
  have h1 : (1 : σ.Extension) ∈ O := by
    change projection σ 1 ∈ Conductor.UnramifiedPrincipalSeries.integralOpenSubgroup (F := F) s
    rw [map_one]
    exact one_mem _
  obtain ⟨K, f, c₀, hc₀, -, hKO, hf⟩ := P.exists_lowerTestVector hn O hO h1
  have hK : ∀ k ∈ (K : Set σ.Extension),
      projection σ k ∈ Conductor.integralSubgroup (ValuativeRel.valuation F).integer s :=
    fun k hk => hKO hk
  obtain ⟨hfin, hval⟩ := IsKPRegularizedIntertwinerAt.scalarValue_eq_of_lower hϖ hn H c hA hσ
    hJ hK hc₀ hf (y := g) (fun b => inv_mul_mul_mem_kpLowerSection_range hn b)
  let A : Set E := {b | g⁻¹ * b.val * g ∈ (K : Set σ.Extension)}
  have hAo : IsOpen A :=
    K.isOpen.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have hA1 : (1 : E) ∈ A := by
    change g⁻¹ * 1 * g ∈ (K : Set σ.Extension)
    rw [mul_one, inv_mul_cancel]
    exact K.one_mem
  have hpos : 0 < μ A := hAo.measure_pos μ ⟨1, hA1⟩
  intro h0
  have hzero : (P.weylTwist hg).scalarValue hn (J f) g = 0 := by
    rw [h0]
    rfl
  rw [hzero] at hval
  have hreal : μ.real A ≠ 0 := (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  exact mul_ne_zero hE (mul_ne_zero (by exact_mod_cast hreal) hc₀) hval.symm

/-- Nonvanishing of a convergent standard operator after a pole-cleared one along a
length-additive product. Let `w₁ w₂` be length-additive, let `J` be the pole-cleared operator
of `w₂` at `R` with nonzero regularizing factor, and let `I` be a convergent standard integral
of `w₁` at `P = R^{w₂}`, for Haar measures. Then `I ∘ J ≠ 0`: on a test vector near the identity
of the big cell, the value at `g₁ g₂` is the regularizing factor times a nonzero constant times
the integral of a nonnegative measure function which is positive near the identity. -/
theorem HasKPIntertwiningIntegral.comp_regularized_ne_zero
    {R P : KPPrincipalSeriesCharacter σ D ε} {w₁ w₂ : Equiv.Perm (Fin (s + 1))}
    {g₁ g₂ : σ.Extension}
    {h₁ : projection σ g₁ = GeneralLinear.permutation (s + 1) F w₁}
    {h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F w₂}
    (hlen : permutationInversionCount (s + 1) (w₁ * w₂) =
      permutationInversionCount (s + 1) w₁ + permutationInversionCount (s + 1) w₂)
    (e : R.weylTwist h₂ = P)
    {μ₁ : @Measure (kpIntertwiningSubgroup σ D hn g₁) (kpIntertwiningBorel σ D hn g₁)}
    {μ₂ : @Measure (kpIntertwiningSubgroup σ D hn g₂) (kpIntertwiningBorel σ D hn g₂)}
    (hμ₁ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g₁; μ₁.IsHaarMeasure)
    (hμ₂ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g₂; μ₂.IsHaarMeasure)
    {I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₁)}
    (hI : HasKPIntertwiningIntegral hn P h₁ μ₁ I)
    {J : KPPrincipalSeriesIntertwiner hn R (R.weylTwist h₂)}
    (hJ : IsKPRegularizedIntertwinerAt hϖ hn R H c hA hσ h₂ μ₂ J)
    (hE : kpIntertwiningRegularizingFactor ϖ w₂
      (kpRootPowerCharacter σ H c n hA hσ R.centralCharacter) ≠ 0) :
    I.comp (Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn R) J e) ≠ 0 := by
  classical
  subst e
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let E₁ := kpIntertwiningSubgroup σ D hn g₁
  let E₂ := kpIntertwiningSubgroup σ D hn g₂
  let : MeasurableSpace E₁ := kpIntertwiningBorel σ D hn g₁
  let : MeasurableSpace E₂ := kpIntertwiningBorel σ D hn g₂
  have : BorelSpace E₁ := ⟨rfl⟩
  have : BorelSpace E₂ := ⟨rfl⟩
  have h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation (s + 1) F (w₁ * w₂) := by
    rw [map_mul, h₁, h₂, map_mul]
  let O : Set σ.Extension := projection σ ⁻¹'
    (Conductor.UnramifiedPrincipalSeries.integralOpenSubgroup (F := F) s : Set _)
  have hO : IsOpen O :=
    (Conductor.UnramifiedPrincipalSeries.integralOpenSubgroup (F := F) s).isOpen.preimage
      D.continuous_projection
  have h1 : (1 : σ.Extension) ∈ O := by
    change projection σ 1 ∈ Conductor.UnramifiedPrincipalSeries.integralOpenSubgroup (F := F) s
    rw [map_one]
    exact one_mem _
  obtain ⟨K, f, c₀, hc₀, -, hKO, hf⟩ := R.exists_lowerTestVector hn O hO h1
  have hK : ∀ k ∈ (K : Set σ.Extension),
      projection σ k ∈ Conductor.integralSubgroup (ValuativeRel.valuation F).integer s :=
    fun k hk => hKO hk
  let x := g₁ * g₂
  have hy (a : E₁) (b : E₂) :
      g₂⁻¹ * b.val * (g₁⁻¹ * a.val * x) ∈ (kpLowerSection σ hn).range := by
    have hb : b.val = kpInversionLift σ hn w₂ (kpInversionCoordinates D hn h₂ b) := by
      rw [← kpInversionCoordinates_symm_val (D := D) h₂, Homeomorph.symm_apply_apply]
    have ha : a.val = kpInversionLift σ hn w₁ (kpInversionCoordinates D hn h₁ a) := by
      rw [← kpInversionCoordinates_symm_val (D := D) h₁, Homeomorph.symm_apply_apply]
    have hmem : g₁ * b.val * g₁⁻¹ * a.val ∈ kpIntertwiningSubgroup σ D hn x := by
      rw [hb, ha, kpInversionLift_mul hlen h₁]
      exact kpInversionLift_mem h₁₂ _
    have h := inv_mul_mul_mem_kpLowerSection_range hn ⟨_, hmem⟩
    have he : x⁻¹ * (g₁ * b.val * g₁⁻¹ * a.val) * x = g₂⁻¹ * b.val * (g₁⁻¹ * a.val * x) := by
      simp only [x]
      group
    rw [he] at h
    exact h
  let m : E₁ → ℝ := fun a => μ₂.real {b : E₂ | g₂⁻¹ * b.val * (g₁⁻¹ * a.val * x) ∈ (K : Set σ.Extension)}
  let Ec := kpIntertwiningRegularizingFactor ϖ w₂
      (kpRootPowerCharacter σ H c n hA hσ R.centralCharacter)
  have hcore (a : E₁) := IsKPRegularizedIntertwinerAt.scalarValue_eq_of_lower hϖ hn H c hA hσ
    hJ hK hc₀ hf (y := g₁⁻¹ * a.val * x) (hy a)
  obtain ⟨hi, hv⟩ := hI (J f) x
  simp only at hi hv
  have hint : (fun a : E₁ => (R.weylTwist h₂).scalarValue hn (J f) (g₁⁻¹ * a.val * x)) =
      fun a => (Ec * c₀) * ((m a : ℝ) : ℂ) := by
    funext a
    rw [(hcore a).2]
    simp only [m, Ec]
    ring
  rw [hint] at hi hv
  have hEc : Ec * c₀ ≠ 0 := mul_ne_zero hE hc₀
  have hmi : Integrable m μ₁ := by
    have h2 : Integrable (fun a : E₁ => ((m a : ℝ) : ℂ)) μ₁ := by
      have h3 := hi.const_mul (Ec * c₀)⁻¹
      refine h3.congr (Filter.Eventually.of_forall fun a => ?_)
      simp only
      rw [← mul_assoc, inv_mul_cancel₀ hEc, one_mul]
    exact h2.re
  have hm0 : 0 ≤ m := fun a => measureReal_nonneg
  let A' : Set E₁ := {a | x⁻¹ * a.val * x ∈ (K : Set σ.Extension)}
  have hA'o : IsOpen A' :=
    K.isOpen.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have hA'1 : (1 : E₁) ∈ A' := by
    change x⁻¹ * 1 * x ∈ (K : Set σ.Extension)
    rw [mul_one, inv_mul_cancel]
    exact K.one_mem
  have hsupp : A' ⊆ Function.support m := by
    intro a ha
    let B : Set E₂ := {b | g₂⁻¹ * b.val * (g₁⁻¹ * a.val * x) ∈ (K : Set σ.Extension)}
    have hBo : IsOpen B :=
      K.isOpen.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)
    have hB1 : (1 : E₂) ∈ B := by
      change g₂⁻¹ * 1 * (g₁⁻¹ * a.val * x) ∈ (K : Set σ.Extension)
      have : g₂⁻¹ * 1 * (g₁⁻¹ * a.val * x) = x⁻¹ * a.val * x := by
        simp only [x]
        group
      rw [this]
      exact ha
    have hBpos : 0 < μ₂ B := hBo.measure_pos μ₂ ⟨1, hB1⟩
    exact (ENNReal.toReal_pos hBpos.ne' (hcore a).1.ne).ne'
  have hpos : 0 < ∫ a, m a ∂μ₁ := by
    rw [integral_pos_iff_support_of_nonneg hm0 hmi]
    exact lt_of_lt_of_le (hA'o.measure_pos μ₁ ⟨1, hA'1⟩) (measure_mono hsupp)
  rw [integral_const_mul, integral_complex_ofReal] at hv
  intro h0
  have hzero : ((R.weylTwist h₂).weylTwist h₁).scalarValue hn (I (J f)) x = 0 := by
    have : I (J f) = (I.comp J) f := rfl
    rw [this, h0]
    rfl
  rw [hzero] at hv
  exact mul_ne_zero hEc (Complex.ofReal_ne_zero.mpr hpos.ne') hv.symm

end Regularized

end Langlands.KazhdanPatterson
