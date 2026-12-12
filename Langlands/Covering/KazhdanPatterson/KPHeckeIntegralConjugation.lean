import Langlands.Covering.KazhdanPatterson.KPSplitUnitHeckeIntegrals
import Langlands.BaseChange.LeviClassSystem
import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Langlands.TraceFormula.TwistedOrbitalConjugation
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! # Conjugation of the star map and the Hecke orbital identity -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa KTheory QuotientIntegration TraceFormula MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection projection_sectionMap sectionMap)
open scoped _root_.Matrix

attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

section RootSum

variable {F : Type*} [Field F] {r : ℕ}

private abbrev SqMatrix (F : Type*) (r : ℕ) := Matrix (Fin r) (Fin r) F

private def skewBasis (p : KPIndexPair r) : SqMatrix F r :=
  Matrix.single p.1.1 p.1.2 1 - Matrix.single p.1.2 p.1.1 1

private def skewLift : (KPIndexPair r → F) →ₗ[F] SqMatrix F r :=
  (Pi.basisFun F (KPIndexPair r)).constr F skewBasis

private def skewUpper : SqMatrix F r →ₗ[F] (KPIndexPair r → F) where
  toFun X p := X p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem skewUpper_lift (v : KPIndexPair r → F) : skewUpper (skewLift v) = v := by
  suffices (skewUpper (F := F) (r := r)).comp skewLift = LinearMap.id from
    DFunLike.congr_fun this v
  apply (Pi.basisFun F (KPIndexPair r)).ext
  intro q
  rw [LinearMap.comp_apply, skewLift, Module.Basis.constr_basis, LinearMap.id_apply,
    Pi.basisFun_apply]
  funext p
  have hrev : ¬ (q.1.2 = p.1.1 ∧ q.1.1 = p.1.2) := by
    rintro ⟨h₁, h₂⟩
    exact (not_lt_of_ge p.2.le) (h₁ ▸ h₂ ▸ q.2)
  have hpair : (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) ↔ p = q := by
    rw [← Prod.mk.injEq, Prod.mk.eta, Prod.mk.eta, ← Subtype.ext_iff, eq_comm]
  change (skewBasis q : SqMatrix F r) p.1.1 p.1.2 = _
  simp [skewBasis, Matrix.single_apply, hrev, hpair, Pi.single_apply]

private theorem skewLift_transpose (v : KPIndexPair r → F) :
    (skewLift v)ᵀ = -skewLift v := by
  simp [skewLift, skewBasis, Matrix.transpose_sum, Matrix.transpose_smul,
    Matrix.transpose_sub, Matrix.transpose_single]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← smul_neg, neg_sub]

private theorem skewLift_upper [NeZero (2 : F)] (X : SqMatrix F r) (hX : Xᵀ = -X) :
    skewLift (skewUpper X) = X := by
  have hadd (i j : Fin r) : X j i = -X i j :=
    congrFun (congrFun hX i) j
  have huv (i j : Fin r) (hij : i < j) : skewLift (skewUpper X) i j = X i j :=
    congr_fun (skewUpper_lift (skewUpper X)) ⟨(i, j), hij⟩
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact huv i j hij
  · have zero_diag (Y : SqMatrix F r) (hY : Yᵀ = -Y) : Y i i = 0 := by
      have h : Y i i = -Y i i := congrFun (congrFun hY i) i
      have hz : (2 : F) * Y i i = 0 := calc
        _ = Y i i + Y i i := two_mul _
        _ = Y i i + (-Y i i) := congrArg (Y i i + ·) h
        _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp hz).resolve_left (NeZero.ne _)
    rw [zero_diag _ (skewLift_transpose _), zero_diag _ hX]
  · have h : skewLift (skewUpper X) i j = -skewLift (skewUpper X) j i :=
      congrFun (congrFun (skewLift_transpose (skewUpper X)) j) i
    rw [h, huv j i hji, ← hadd j i]

/-- The operator on strictly upper-triangular coordinates induced by congruence
`X ↦ AXAᵀ` on skew-symmetric matrices. -/
def kpSkewCongruence (A : Matrix (Fin r) (Fin r) F) :
    (KPIndexPair r → F) →ₗ[F] (KPIndexPair r → F) :=
  skewUpper ∘ₗ mulRightLinearMap (Fin r) F Aᵀ ∘ₗ
    mulLeftLinearMap (Fin r) F A ∘ₗ skewLift

private theorem skewLift_congruence [NeZero (2 : F)] (A : SqMatrix F r)
    (v : KPIndexPair r → F) :
    skewLift (kpSkewCongruence A v) = A * skewLift v * Aᵀ := by
  change skewLift (skewUpper (A * skewLift v * Aᵀ)) = _
  apply skewLift_upper
  simp [Matrix.transpose_mul, skewLift_transpose, Matrix.mul_assoc]

private def skewCongruenceEquiv [NeZero (2 : F)] (x : GeneralLinear r F) :
    (KPIndexPair r → F) ≃ₗ[F] (KPIndexPair r → F) := by
  have hcomp (A B X : SqMatrix F r) :
      A * (B * X * Bᵀ) * Aᵀ = (A * B) * X * (Bᵀ * Aᵀ) := by
    simp only [Matrix.mul_assoc]
  refine LinearEquiv.ofLinearMap (kpSkewCongruence (x : SqMatrix F r))
    (kpSkewCongruence (↑x⁻¹ : SqMatrix F r)) ?_ ?_
  all_goals
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    change (skewUpper (_ * skewLift (kpSkewCongruence _ v) * _)) = v
    rw [skewLift_congruence, hcomp]
    simp only [← Matrix.transpose_mul, ← Units.val_mul,
      mul_inv_cancel, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.transpose_one,
      Matrix.mul_one, skewUpper_lift]

private theorem skewDerivation_apply (g : SqMatrix F r) (v : KPIndexPair r → F) :
    (kpSkewDerivationMatrix g).toLin' v = skewUpper (g * skewLift v + skewLift v * gᵀ) := by
  let D : SqMatrix F r →ₗ[F] SqMatrix F r :=
    mulLeftLinearMap (Fin r) F g + mulRightLinearMap (Fin r) F gᵀ
  suffices (kpSkewDerivationMatrix g).toLin' = skewUpper ∘ₗ D ∘ₗ skewLift from
    DFunLike.congr_fun this v
  apply (Pi.basisFun F (KPIndexPair r)).ext
  intro q
  funext p
  have hm (i j k l : Fin r) :
      (g * Matrix.single k l (1 : F)) i j = if l = j then g i k else 0 := by
    split_ifs with h
    · subst j
      simp
    · exact Matrix.mul_single_apply_of_ne 1 k l i j (Ne.symm h) g
  have hm' (i j k l : Fin r) :
      (Matrix.single k l (1 : F) * gᵀ) i j = if i = k then g j l else 0 := by
    rw [show (Matrix.single k l (1 : F) * gᵀ) i j =
      (Matrix.single k l (1 : F) * gᵀ)ᵀ j i from rfl, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_single, hm]
    simp only [eq_comm]
  change (kpSkewDerivationMatrix g).toLin' ((Pi.basisFun F (KPIndexPair r)) q) p =
    skewUpper (D (skewLift ((Pi.basisFun F (KPIndexPair r)) q))) p
  rw [skewLift, Module.Basis.constr_basis, Pi.basisFun_apply, Matrix.toLin'_apply,
    Matrix.mulVec_single_one, Matrix.col_apply]
  change _ = (g * skewBasis q + skewBasis q * gᵀ : SqMatrix F r) p.1.1 p.1.2
  simp only [skewBasis, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_apply, Matrix.sub_apply,
    hm, hm', kpSkewDerivationMatrix]

/-- The determinant of the skew derivation is invariant under conjugation. -/
theorem kpRootSumDiscriminant_conj [NeZero (2 : F)] (x g : GeneralLinear r F) :
    kpRootSumDiscriminant (↑(x⁻¹ * g * x) : SqMatrix F r) =
      kpRootSumDiscriminant (g : SqMatrix F r) := by
  let e := skewCongruenceEquiv x⁻¹
  have he' (v : KPIndexPair r → F) :
      skewLift (e.symm v) = (x : SqMatrix F r) * skewLift v * (x : SqMatrix F r)ᵀ := by
    change skewLift (kpSkewCongruence (↑(x⁻¹)⁻¹ : SqMatrix F r) v) = _
    rw [skewLift_congruence, inv_inv]
  have hx : (↑x⁻¹ : SqMatrix F r) * (x : SqMatrix F r) = 1 := x.inv_val
  have hxt : (x : SqMatrix F r)ᵀ * (↑x⁻¹ : SqMatrix F r)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hx, Matrix.transpose_one]
  have hskew (v : KPIndexPair r → F) :
      let X := skewLift v
      ((g : SqMatrix F r) * X + X * (g : SqMatrix F r)ᵀ)ᵀ =
        -((g : SqMatrix F r) * X + X * (g : SqMatrix F r)ᵀ) := by
    dsimp only
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      skewLift_transpose, neg_mul, mul_neg, ← neg_add, add_comm]
  have h :
      (e : _ →ₗ[F] _) ∘ₗ (kpSkewDerivationMatrix (g : SqMatrix F r)).toLin' ∘ₗ
        (e.symm : _ →ₗ[F] _) =
      (kpSkewDerivationMatrix (↑(x⁻¹ * g * x) : SqMatrix F r)).toLin' := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, skewDerivation_apply]
    change skewUpper ((↑x⁻¹ : SqMatrix F r) * skewLift (skewUpper _) *
      (↑x⁻¹ : SqMatrix F r)ᵀ) = _
    rw [skewLift_upper _ (hskew (e.symm v)), he']
    simp only [Matrix.mul_add, Matrix.add_mul, Units.val_mul]
    congr 1
    let X := skewLift v
    let A : SqMatrix F r := ↑x⁻¹
    let B : SqMatrix F r := ↑x
    have h₁ : A * ((g : SqMatrix F r) * (B * X * Bᵀ)) * Aᵀ =
        (A * (g : SqMatrix F r) * B) * X := by
      rw [show A * ((g : SqMatrix F r) * (B * X * Bᵀ)) * Aᵀ =
        (A * g * B) * X * (Bᵀ * Aᵀ) by simp only [Matrix.mul_assoc], hxt, Matrix.mul_one]
    have h₂ : A * ((B * X * Bᵀ) * (g : SqMatrix F r)ᵀ) * Aᵀ =
        X * (A * (g : SqMatrix F r) * B)ᵀ := by
      rw [show A * ((B * X * Bᵀ) * (g : SqMatrix F r)ᵀ) * Aᵀ =
        (A * B) * X * (Bᵀ * (g : SqMatrix F r)ᵀ * Aᵀ) by simp only [Matrix.mul_assoc],
        hx, Matrix.one_mul]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h₁, h₂]
  simpa only [kpRootSumDiscriminant, LinearMap.det_toLin', h] using
    LinearMap.det_conj (kpSkewDerivationMatrix (g : SqMatrix F r)).toLin' e

end RootSum

section Star

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

/-- The quadratic sign of the star map is a class function. -/
theorem kpStarSign_conj [NeZero (2 : F)] (x γ : GeneralLinear r F) :
    kpStarSign (x⁻¹ * γ * x) = kpStarSign γ := by
  unfold kpStarSign
  rw [BaseChange.charpoly_conj, kpRootSumDiscriminant_conj]

private theorem conjugate_inl_mul {G A : Type*} [Group G] [CommGroup A]
    (σ : CentralTwoCocycle G A) (x y : σ.Extension) (a : A) :
    x⁻¹ * (inl σ a * y) * x = inl σ a * (x⁻¹ * y * x) := by
  have h := Subgroup.mem_center_iff.mp (σ.inl_mem_center a) x⁻¹
  rw [← mul_assoc x⁻¹, h]
  simp only [mul_assoc]

/-- The corrected star lift of a conjugate is conjugation of the corrected star lift by
the section value at the conjugating element. -/
theorem kpTwistedStarMap_conj (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (x γ : GeneralLinear r F) :
    let σ := κ.pointwiseMul (determinantTwist H c)
    kpTwistedStarMap hn κ H c (x⁻¹ * γ * x) =
      (sectionMap σ x)⁻¹ * kpTwistedStarMap hn κ H c γ * sectionMap σ x := by
  let σ := κ.pointwiseMul (determinantTwist H c)
  let xlift := sectionMap σ x
  have hp : kpNthPowerLift σ n (x⁻¹ * γ * x) =
      xlift⁻¹ * kpNthPowerLift σ n γ * xlift := by
    have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
    have hπ : projection σ (xlift⁻¹ * sectionMap σ γ * xlift) = x⁻¹ * γ * x := by simp [xlift]
    rw [← hπ, ← pow_eq_kpNthPowerLift σ hA]
    simpa only [inv_inv, kpNthPowerLift] using
      (conj_pow (a := xlift⁻¹) (b := sectionMap σ γ) (i := n))
  have hc : kpDeterminantStarCorrection H c (x⁻¹ * γ * x) = kpDeterminantStarCorrection H c γ := by
    simp [kpDeterminantStarCorrection, mul_left_comm, mul_assoc]
  change kpTwistedStarMap hn κ H c (x⁻¹ * γ * x) = xlift⁻¹ * kpTwistedStarMap hn κ H c γ * xlift
  unfold kpTwistedStarMap
  rw [conjugate_inl_mul, hc]
  congr 1
  unfold kpStarMap
  split_ifs with he
  · have : NeZero (2 : F) := ⟨fun h2 => hn (by
      obtain ⟨k, rfl⟩ := he
      rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul])⟩
    rw [conjugate_inl_mul, kpStarSign_conj, hp]
  · exact hp

end Star

section Orbital

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

private theorem inv_mul_mul_pow {G : Type*} [Group G] (x γ : G) (n : ℕ) :
    (x⁻¹ * γ * x) ^ n = x⁻¹ * γ ^ n * x := by
  simpa only [inv_inv] using (conj_pow (a := x⁻¹) (b := γ) (i := n))

/-- The Weyl factor in the Hecke orbital identity is a class function. -/
theorem kpWeylDiscriminantFactor_conj (x γ : GeneralLinear r F) :
    kpWeylDiscriminantFactor (x⁻¹ * γ * x) = kpWeylDiscriminantFactor γ := by
  have h := BaseChange.weylDiscriminant_conj x⁻¹ γ
  rw [inv_inv] at h
  simp only [kpWeylDiscriminantFactor, h]

variable (hn : (n : F) ≠ 0)
  (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

private theorem commute_star_section_centralizer (γ g : GeneralLinear r F)
    (hg : g ∈ BaseChange.glCentralizer γ) :
    Commute (sectionMap (κ.pointwiseMul (determinantTwist H c)) g) (kpTwistedStarMap hn κ H c γ) := by
  rw [BaseChange.glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hg
  apply commute_kpTwistedStarMap_of_commute_projection
  rw [projection_sectionMap]
  exact hg

/-- On transporting the measure by the quotient homeomorphism, the covered orbital
integral at a corrected star lift is preserved under conjugation. -/
theorem coverOrbitalIntegral_kpTwistedStarMap_conj (x γ : GeneralLinear r F)
    (ν : Measure (LeftQuotient (BaseChange.glCentralizer γ))) :
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ f : σ.Extension → ℂ,
      coverOrbitalIntegral σ (x⁻¹ * γ * x) (kpTwistedStarMap hn κ H c (x⁻¹ * γ * x))
        (Measure.map (twistedQuotientConj (MonoidHom.id _) x γ) ν) f =
      coverOrbitalIntegral σ γ (kpTwistedStarMap hn κ H c γ) ν f := by
  intro σ f
  let e : LeftQuotient (BaseChange.glCentralizer γ) ≃ᵐ
      LeftQuotient (BaseChange.glCentralizer (x⁻¹ * γ * x)) :=
    (twistedQuotientConj (MonoidHom.id (GeneralLinear r F)) x γ).toMeasurableEquiv
  let hC := commute_star_section_centralizer hn κ H c
  rw [coverOrbitalIntegral_eq_integral_coverOrbitFunction σ _ _ (hC (x⁻¹ * γ * x)),
    coverOrbitalIntegral_eq_integral_coverOrbitFunction σ _ _ (hC γ)]
  change (∫ q, coverOrbitFunction σ (x⁻¹ * γ * x) _ _ f q ∂Measure.map e ν) = _
  rw [integral_map_equiv e]
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | h g =>
    change f ((sectionMap σ (x⁻¹ * g))⁻¹ * kpTwistedStarMap hn κ H c (x⁻¹ * γ * x) *
        sectionMap σ (x⁻¹ * g)) =
      f ((sectionMap σ g)⁻¹ * kpTwistedStarMap hn κ H c γ * sectionMap σ g)
    have hp : projection σ ((sectionMap σ x)⁻¹ * sectionMap σ g) = x⁻¹ * g := by simp
    rw [kpTwistedStarMap_conj, ← hp, sectionMap_inv_mul_mul_eq_of_projection]
    congr 1
    let X := sectionMap σ x
    let G := sectionMap σ g
    change (X⁻¹ * G)⁻¹ * (X⁻¹ * kpTwistedStarMap hn κ H c γ * X) * (X⁻¹ * G) =
      G⁻¹ * kpTwistedStarMap hn κ H c γ * G
    group

/-- The Hecke orbital identity at a corrected star lift transports from a conjugate. -/
theorem kpHeckeIntegralIdentity_of_conj (x γ : GeneralLinear r F) :
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ (φ : GeneralLinear r F → ℂ) (φt : σ.Extension → ℂ),
    KPHeckeIntegralIdentity σ φ φt (x⁻¹ * γ * x) (kpTwistedStarMap hn κ H c (x⁻¹ * γ * x)) →
    KPHeckeIntegralIdentity σ φ φt γ (kpTwistedStarMap hn κ H c γ) := by
  intro σ φ φt h ν hν hInv
  let θ := MonoidHom.id (GeneralLinear r F)
  let e : LeftQuotient (BaseChange.glCentralizer γ) ≃ₜ
      LeftQuotient (BaseChange.glCentralizer (x⁻¹ * γ * x)) :=
    twistedQuotientConj θ x γ
  have hregular : (Measure.map e ν).Regular := by
    let := hν
    exact Measure.Regular.map e
  have hinv (g : GeneralLinear r F) :
      MeasurePreserving (rightTranslate (BaseChange.glCentralizer (x⁻¹ * γ * x)) g)
        (Measure.map e ν) (Measure.map e ν) := by
    let R := rightTranslate (BaseChange.glCentralizer γ) g
    let R' := rightTranslate (BaseChange.glCentralizer (x⁻¹ * γ * x)) g
    refine ⟨R'.continuous.measurable, ?_⟩
    change Measure.map R' (Measure.map e ν) = Measure.map e ν
    have he : R' ∘ e = e ∘ R := by
      funext q
      induction q using Quotient.inductionOn with
      | h a =>
        change Quotient.mk _ ((x⁻¹ * a) * g) = Quotient.mk _ (x⁻¹ * (a * g))
        exact congrArg (Quotient.mk _) (mul_assoc x⁻¹ a g)
    rw [Measure.map_map R'.continuous.measurable e.continuous.measurable, he,
      ← Measure.map_map e.continuous.measurable R.continuous.measurable, (hInv g).map_eq]
  have hp := h (Measure.map e ν) hregular hinv
  have ho : orbitalIntegral (x⁻¹ * γ * x) (Measure.map e ν) φ = orbitalIntegral γ ν φ :=
    twistedOrbitalIntegral_twistedQuotientConj θ x γ ν φ
  have hc : coverOrbitalIntegral σ (x⁻¹ * γ * x) (kpTwistedStarMap hn κ H c (x⁻¹ * γ * x))
      (Measure.map e ν) φt = coverOrbitalIntegral σ γ (kpTwistedStarMap hn κ H c γ) ν φt :=
    coverOrbitalIntegral_kpTwistedStarMap_conj hn κ H c x γ ν φt
  rw [inv_mul_mul_pow, kpWeylDiscriminantFactor_conj, kpWeylDiscriminantFactor_conj,
    hc, ho] at hp
  exact hp

end Orbital

/-- The unit Hecke orbital identity for every element conjugate to a diagonal element
and whose \(n\)-th power is regular semisimple. -/
theorem kpHeckeIntegralIdentity_unit_of_diagonal_conj
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} [NeZero n] (hn : (n : F) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty)
    (hA : ∀ w : rootsOfUnity n F, w ^ n = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection σ)), IsKPNormalizedIntegralSplitData σ D hn →
    ∀ (χt : Subgroup.center σ.Extension →* ℂˣ) (χ : Fˣ →* ℂˣ),
    (∀ z : Fˣ, χt ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n hA z⟩ = χ z) →
    ∀ (φ : GeneralLinear r F → ℂ) (φt : σ.Extension → ℂ),
    IsSphericalCosetFunction (BaseChange.TwistedVanDijk.integralGL F r) scalar χ 1 1 φ →
    IsSphericalCosetFunction D.lift.range (Subgroup.center σ.Extension).subtype χt 1 1 φt →
    ∀ ξ : GeneralLinear r F, JacquetLanglands.IsRegularSemisimple (ξ ^ n) →
      (∃ (x : GeneralLinear r F) (a : Fin r → Fˣ), x⁻¹ * ξ * x = diagonalUnits a) →
      KPHeckeIntegralIdentity σ φ φt ξ (kpTwistedStarMap hn κ H c ξ) := by
  intro κ σ D hD χt χ hχ φ φt hφ hφt ξ hξ hsplit
  obtain ⟨x, a, ha⟩ := hsplit
  apply kpHeckeIntegralIdentity_of_conj hn κ H c x ξ φ φt
  rw [ha]
  apply kpHeckeIntegralIdentity_unit_diagonal hn hζ hA H c hH hc ψ hψ D hD χt χ hχ φ φt hφ hφt
  rw [← ha, inv_mul_mul_pow]
  exact BaseChange.isRegularSemisimple_conj hξ x

end Langlands.KazhdanPatterson
