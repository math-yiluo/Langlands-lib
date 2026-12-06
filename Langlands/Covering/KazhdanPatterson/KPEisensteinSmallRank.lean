import Langlands.Covering.KazhdanPatterson.KPEisensteinZeroSumReduction

/-! # The Kazhdan–Patterson continuation in ranks zero and one -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.Covering.GenuineAutomorphic

open NumberField MeasureTheory Langlands.GeneralLinear Langlands.Global

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

/-- In every rank, the identity permutation contributes the section itself. -/
theorem borelIntertwiningIntegral_one (U : UnipotentLiftFamily p s)
    (μ : @Measure (Adeles K) (borel (Adeles K))) (f : E → ℂ) (g : E) :
    borelIntertwiningIntegral U μ 1 f g = f g := by
  let _ : MeasurableSpace (Adeles K) := borel (Adeles K)
  let I := ↥(permutationInversions r (1 : Equiv.Perm (Fin r))⁻¹)
  let _ : IsEmpty I := ⟨fun i => by
    have h := (mem_permutationInversions_iff r _ i.val).mp i.property
    exact (not_lt_of_ge h.1.le) (by simpa using h.2)⟩
  have hmatrix (Y : I → Adeles K) : weylInversionMatrix 1 Y = 0 := by
    ext i j
    by_cases h : (i, j) ∈ permutationInversions r (1 : Equiv.Perm (Fin r))⁻¹
    · exact isEmptyElim (α := I) ⟨(i, j), h⟩
    · simp only [weylInversionMatrix, Matrix.of_apply, dite_eq_right h, Matrix.zero_apply]
  have hlift : borelUnipotentLift U 0 = 1 := by
    have hcol (j : Fin r) : borelColumnLift U 0 j = 1 := by
      have hblock : borelColumnBlock (0 : Matrix (Fin r) (Fin r) (Adeles K)) j = 0 := by
        ext i k
        simp [borelColumnBlock]
      rw [borelColumnLift, hblock]
      exact map_one _
    simp [borelUnipotentLift, hcol]
  have hperm : GroupScheme.GeneralLinear.permGL K (1 : Equiv.Perm (Fin r)) = 1 :=
    Units.ext (GroupScheme.GeneralLinear.permMatrix_one K)
  have hfun : borelIntertwiningIntegrand U 1 f g = fun _ : I → Adeles K => f g := by
    funext Y
    simp [borelIntertwiningIntegrand, hperm, hmatrix Y, hlift]
  unfold borelIntertwiningIntegral
  rw [hfun, integral_const, measureReal_def, Measure.pi_empty_univ]
  simp

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction

section SmallRank

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

section SubsingletonRank

variable [Subsingleton (Fin r)]

omit [NumberField K] in
private theorem kpRationalPoint_is_diagonal (γ : RationalGL K r) :
    ∃ d : Fin r → Kˣ, GroupScheme.GeneralLinear.diagonalMatrixUnits K d = γ := by
  have hmul (X Y : Matrix (Fin r) (Fin r) K) (i : Fin r) :
      (X * Y) i i = X i i * Y i i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro j _ hj
      exact (hj (Subsingleton.elim _ _)).elim
    · simp
  let d (i : Fin r) : Kˣ :=
    ⟨γ.val i i, γ.inv i i,
      (hmul γ.val γ.inv i).symm.trans (by rw [γ.val_inv, Matrix.one_apply_eq]),
      (hmul γ.inv γ.val i).symm.trans (by rw [γ.inv_val, Matrix.one_apply_eq])⟩
  refine ⟨d, Units.ext ?_⟩
  rw [GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
  ext i j
  rw [Subsingleton.elim j i, Matrix.diagonal_apply_eq]

omit [NumberField K] in
private theorem genuineEisensteinSeries_smallRank {E : Type v} [Group E]
    (s : RationalGL K r →* E) {f : E → ℂ} (hf : f ∈ rationalTorusInvariantFunctions s) (g : E) :
    genuineEisensteinSeries s (BlockShape.singletons r) f g = f g := by
  let B := BlockShape.singletons r
  have hB (γ : RationalGL K r) : γ ∈ B.parabolic K := by
    rw [BlockShape.singletons_mem_parabolic_iff]
    exact fun i j hij => (hij.ne (Subsingleton.elim _ _)).elim
  let _ : Subsingleton (RationalParabolicCosets K B) := ⟨fun a b =>
    Quotient.inductionOn₂ a b fun γ δ => Quotient.sound (by
      change QuotientGroup.rightRel (B.parabolic K) γ δ
      rw [QuotientGroup.rightRel_apply]
      exact hB (δ * γ⁻¹))⟩
  let e : RationalParabolicCosets K B := Quotient.mk _ 1
  have hterm (q : RationalParabolicCosets K B) : f (s (Quotient.out q) * g) = f g := by
    obtain ⟨d, hd⟩ := kpRationalPoint_is_diagonal (Quotient.out q)
    rw [← hd]
    exact (mem_rationalTorusInvariantFunctions s f).mp hf d g
  change (∑' q : RationalParabolicCosets K B, f (s (Quotient.out q) * g)) = f g
  rw [tsum_eq_single e (fun q hq => (hq (Subsingleton.elim _ _)).elim), hterm]

private theorem zeroSumParameter_smallRank (ν : BorelZeroSumParameters r) :
    (ν : Fin r → ℂ) = 0 := by
  funext i
  have hsum : ∑ j, ν.val j = ν.val i := by
    rw [Finset.sum_eq_single i]
    · intro j _ hj
      exact (hj (Subsingleton.elim _ _)).elim
    · simp
  exact hsum.symm.trans ((borelParameterSum_apply ν.val).symm.trans ν.property)

end SubsingletonRank

variable {n : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- The continuation properties on a cover of `GL₀` or `GL₁`. The parameter `r`
is restricted by `Subsingleton (Fin r)`. -/
def KPEisensteinSmallRankContinuation : Prop :=
  Subsingleton (Fin r) → KPEisensteinContinuationProperties D c hOpen hπ hA σ hσ ε μ

/-- In ranks zero and one, the rational Eisenstein sum has one term and the Weyl group
is trivial. The determinant twist gives the continuation on the full parameter space. -/
theorem kpEisensteinSmallRankContinuation :
    KPEisensteinSmallRankContinuation D c hOpen hπ hA σ hσ ε μ := by
  intro hr
  let _ : Subsingleton (Fin r) := hr
  apply kpEisensteinContinuationProperties_of_zeroSum
  refine ⟨fun _ _ f => f, fun _ _ _ f => f, fun _ => Set.univ, fun ω _ _ _ => ?_⟩
  refine ⟨?_, fun f _ g => ⟨isMeromorphicOn_const (f g), fun _ => isMeromorphicOn_const (f g)⟩, ?_⟩
  · intro ν _ f hf F hF
    have hflat : F ν.val = f := by
      rw [hF.eq_flatBorelFamily, zeroSumParameter_smallRank, flatBorelFamily_zero]
    refine ⟨?_, ?_⟩
    · funext g
      rw [hflat, kpEisensteinSeries, genuineEisensteinSeries_smallRank σ hf.2]
    · intro w g t _
      let _ := D.adelicTopology
      have hw : w = 1 := by
        apply Equiv.ext
        intro i
        exact Subsingleton.elim _ _
      subst w
      rw [hflat, borelIntertwiningIntegral_one]
      simp [zeroSumParameter_smallRank ν, borelHeightCharacter]
  · intro w ω₁ hconj f hf
    have hw : w = 1 := by
      apply Equiv.ext
      intro i
      exact Subsingleton.elim _ _
    subst w
    have hperm : GroupScheme.GeneralLinear.permGL K (1 : Equiv.Perm (Fin r)) = 1 :=
      Units.ext (GroupScheme.GeneralLinear.permMatrix_one K)
    have hω : ω₁ = ω := by
      apply MonoidHom.ext
      intro m
      exact hconj.apply_eq (m := m) (m₀ := m) (by simp [hperm])
    subst ω₁
    exact ⟨fun _ _ => hf, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩

end SmallRank

end Langlands.KazhdanPatterson
