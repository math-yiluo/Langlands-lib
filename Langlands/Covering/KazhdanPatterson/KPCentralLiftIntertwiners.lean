import Langlands.Covering.KazhdanPatterson.KPRegularizedIntertwinerComposition

/-! # Scalar operators of genuine intertwiners and central changes of lift -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutationInversions permutationInversionCount)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u

/-! ### The map of an intertwiner on scalar value functions -/

section ScalarOperator

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

theorem KPPrincipalSeriesCharacter.scalarValue_smul_apply (X : KPPrincipalSeriesCharacter σ D ε)
    (c : ℂ) (v : letI := D.topology; (X.principalSeries hn).obj) (x : σ.Extension) :
    X.scalarValue hn (c • v) x = c * X.scalarValue hn v x :=
  rfl

namespace KPPrincipalSeriesIntertwiner

/-- The map induced by an intertwiner on scalar value functions: the scalar function of a vector
    of the source goes to the scalar function of its image, and every other function to `0`. -/
def scalarOp {A B : KPPrincipalSeriesCharacter σ D ε} (J : KPPrincipalSeriesIntertwiner hn A B)
    (φ : σ.Extension → ℂ) : σ.Extension → ℂ := by
  classical
  exact if h : ∃ v : (letI := D.topology; (A.principalSeries hn).obj), A.scalarValue hn v = φ
    then B.scalarValue hn (J h.choose) else 0

theorem scalarOp_scalarValue {A B : KPPrincipalSeriesCharacter σ D ε}
    (J : KPPrincipalSeriesIntertwiner hn A B) (v : letI := D.topology; (A.principalSeries hn).obj) :
    scalarOp hn J (A.scalarValue hn v) = B.scalarValue hn (J v) := by
  have h : ∃ v' : (letI := D.topology; (A.principalSeries hn).obj),
      A.scalarValue hn v' = A.scalarValue hn v := ⟨v, rfl⟩
  unfold scalarOp
  rw [dite_eq_left_of_eq_true (eq_true h), A.scalarValue_injective hn h.choose_spec]

theorem scalarOp_castTarget {A B B' : KPPrincipalSeriesCharacter σ D ε} (e : B = B')
    (J : KPPrincipalSeriesIntertwiner hn A B) :
    scalarOp hn (castTarget hn e J) = scalarOp hn J := by
  subst e
  rfl

theorem scalarOp_comp {A B C : KPPrincipalSeriesCharacter σ D ε}
    (J : KPPrincipalSeriesIntertwiner hn B C) (K : KPPrincipalSeriesIntertwiner hn A B)
    (v : letI := D.topology; (A.principalSeries hn).obj) :
    scalarOp hn (J.comp K) (A.scalarValue hn v) =
      scalarOp hn J (scalarOp hn K (A.scalarValue hn v)) := by
  rw [scalarOp_scalarValue, scalarOp_scalarValue, scalarOp_scalarValue,
    Representation.IntertwiningMap.comp_apply]

theorem scalarOp_smul {A B : KPPrincipalSeriesCharacter σ D ε} (c : ℂ)
    (J : KPPrincipalSeriesIntertwiner hn A B) (v : letI := D.topology; (A.principalSeries hn).obj) :
    scalarOp hn (c • J) (A.scalarValue hn v) = c • scalarOp hn J (A.scalarValue hn v) := by
  rw [scalarOp_scalarValue, scalarOp_scalarValue, Representation.IntertwiningMap.smul_apply]
  rfl

/-- The map on scalar functions is homogeneous on all functions: functions which are not
    scalar functions of vectors go to `0`, and so do their nonzero multiples. -/
theorem scalarOp_smul_apply {A B : KPPrincipalSeriesCharacter σ D ε}
    (J : KPPrincipalSeriesIntertwiner hn A B) (a : ℂ) (φ : σ.Extension → ℂ) :
    scalarOp hn J (a • φ) = a • scalarOp hn J φ := by
  by_cases ha : a = 0
  · subst ha
    have h0 : (0 : ℂ) • φ = A.scalarValue hn (0 : letI := D.topology; (A.principalSeries hn).obj) := by
      funext x
      simp only [Pi.smul_apply, zero_smul]
      rfl
    rw [h0, scalarOp_scalarValue, map_zero, zero_smul]
    rfl
  by_cases hφ : ∃ v : (letI := D.topology; (A.principalSeries hn).obj), A.scalarValue hn v = φ
  · obtain ⟨v, rfl⟩ := hφ
    have hs : a • A.scalarValue hn v = A.scalarValue hn (a • v) := rfl
    rw [hs, scalarOp_scalarValue, scalarOp_scalarValue, map_smul]
    rfl
  · have hφ' : ¬∃ v : (letI := D.topology; (A.principalSeries hn).obj),
        A.scalarValue hn v = a • φ := by
      rintro ⟨v, hv⟩
      apply hφ
      refine ⟨a⁻¹ • v, ?_⟩
      have hs : A.scalarValue hn (a⁻¹ • v) = a⁻¹ • A.scalarValue hn v := rfl
      rw [hs, hv, smul_smul, inv_mul_cancel₀ ha, one_smul]
    classical
    unfold scalarOp
    rw [dite_eq_right_iff.mpr (fun h => absurd h hφ'), dite_eq_right_iff.mpr (fun h => absurd h hφ),
      smul_zero]

end KPPrincipalSeriesIntertwiner

end ScalarOperator

/-! ### Coefficients and lifts of the identity permutation -/

section Central

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ D ε)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Coefficients are central in the cover. -/
theorem inl_mul_comm (a : rootsOfUnity n F) (x : σ.Extension) : inl σ a * x = x * inl σ a :=
  (Subgroup.mem_center_iff.mp (σ.ker_projection_le_center (by
    rw [MonoidHom.mem_ker, NormalizedTwoCocycle.Extension.projection_inl])) x).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A lift of the identity permutation is a coefficient. -/
theorem eq_inl_of_projection_eq_one {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F 1) : g = inl σ g.left := by
  have h1 : g.right = 1 := by
    rw [← NormalizedTwoCocycle.Extension.projection_apply, hg, map_one]
  exact NormalizedTwoCocycle.Extension.ext rfl h1

/-- The Weyl pullback along a lift of the identity permutation is the inducing datum itself:
    conjugation by a central element is trivial. -/
theorem KPPrincipalSeriesCharacter.weylTwist_eq_self_of_projection_eq_one
    (X : KPPrincipalSeriesCharacter σ D ε) {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F 1) : X.weylTwist hg = X := by
  have hcomm : ∀ y : σ.Extension, y * g = g * y := fun y =>
    Subgroup.mem_center_iff.mp (σ.ker_projection_le_center (by
      rw [MonoidHom.mem_ker, hg, map_one])) y
  have hconj : ∀ x, torusPermutationConj σ hg x = x := fun x => by
    apply Subtype.ext
    rw [torusPermutationConj_apply_coe, mul_assoc, hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
  have hS : (X.weylTwist hg).subgroup = X.subgroup := by
    ext x
    change torusPermutationConj σ hg x ∈ X.subgroup ↔ x ∈ X.subgroup
    rw [hconj]
  refine KPPrincipalSeriesCharacter.eq_of_subgroup_character _ _ hS ?_
  intro x
  change X.character ⟨torusPermutationConj σ hg x.val, _⟩ = _
  congr 1
  exact Subtype.ext (hconj x.val)

/-- The Weyl pullback along a lift of a permutation equal to the identity. -/
theorem KPPrincipalSeriesCharacter.weylTwist_eq_self_of_perm_eq_one
    (X : KPPrincipalSeriesCharacter σ D ε) {w : Equiv.Perm (Fin (s + 1))} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F w) (hw : w = 1) : X.weylTwist hg = X := by
  subst hw
  exact X.weylTwist_eq_self_of_projection_eq_one hg

/-- Right translation by a coefficient multiplies scalar values by its character value. -/
theorem KPPrincipalSeriesCharacter.scalarValue_mul_inl (X : KPPrincipalSeriesCharacter σ D ε)
    (v : letI := D.topology; (X.principalSeries hn).obj) (a : rootsOfUnity n F)
    (x : σ.Extension) :
    X.scalarValue hn v (x * inl σ a) = (ε.val a : ℂ) * X.scalarValue hn v x := by
  let : TopologicalSpace σ.Extension := D.topology
  rw [← X.scalarValue_action hn (inl σ a) x v,
    GenuineSmoothRep.coefficient_action (inl σ) ε (X.principalSeries hn) a v]
  rfl

/-- Left translation by a coefficient multiplies scalar values by its character value. -/
theorem KPPrincipalSeriesCharacter.scalarValue_inl_mul (X : KPPrincipalSeriesCharacter σ D ε)
    (v : letI := D.topology; (X.principalSeries hn).obj) (a : rootsOfUnity n F)
    (x : σ.Extension) :
    X.scalarValue hn v (inl σ a * x) = (ε.val a : ℂ) * X.scalarValue hn v x := by
  rw [inl_mul_comm, X.scalarValue_mul_inl hn]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The identity permutation inverts no positive root. -/
theorem permutationInversions_one_eq_empty :
    permutationInversions (s + 1) (1 : Equiv.Perm (Fin (s + 1))) = ∅ := by
  rw [← Finset.card_eq_zero, ← GeneralLinear.permutationInversionCount_eq_card_permutationInversions,
    GeneralLinear.permutationInversionCount_one]

/-- The coordinate integral for a lift of the identity is evaluation at `g⁻¹ x`. -/
private theorem integral_kpInversionMeasure_one {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F 1) (μF : @Measure F (borel F))
    (S : σ.Extension → ℂ) (x : σ.Extension) :
    ∫ a, S (g⁻¹ * a.val * x) ∂(kpInversionMeasure D hn hg μF) = S (g⁻¹ * x) := by
  let : MeasurableSpace F := borel F
  have hlift : ∀ X, kpInversionLift σ hn (1 : Equiv.Perm (Fin (s + 1))) X = 1 := by
    intro X
    rw [kpInversionLift]
    exact (congrArg (kpUpperUnipotentLift σ hn)
      (Subtype.ext (GeneralLinear.PositiveSpherical.inversionCoordinates_symm_one X) :
        (_ : GeneralLinear.upperUnipotent (s + 1) F) = 1)).trans (map_one _)
  have hfun : (fun X => (fun a : kpIntertwiningSubgroup σ D hn g => S (g⁻¹ * a.val * x))
      ⟨kpInversionLift σ hn (1 : Equiv.Perm (Fin (s + 1))) X, kpInversionLift_mem hg X⟩) =
      fun _ => S (g⁻¹ * x) := by
    funext X
    change S (g⁻¹ * kpInversionLift σ hn 1 X * x) = _
    rw [hlift X, mul_one]
  rw [integral_kpInversionMeasure hg μF (fun a : kpIntertwiningSubgroup σ D hn g =>
    S (g⁻¹ * a.val * x)), hfun, Measure.pi_of_empty (x := isEmptyElim), integral_const]
  simp

/-- For a lift `g` of the identity permutation, a regularized family acts on scalar values by
    the inverse of the coefficient character at `g`. -/
theorem IsKPRegularizedIntegralFamily.scalarValue_one {g : σ.Extension}
    {hg : projection σ g = GeneralLinear.permutation (s + 1) F 1}
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    (hμ : IsKPIntertwiningHaarMeasure σ D hn μF 1 g μ)
    {R : KPUnramifiedIntertwinerFamily hϖ hn P hg}
    (hR : IsKPRegularizedIntegralFamily hϖ hn P hg H c hA hσ μ R) (z : Fin (s + 1) → ℂˣ)
    (v : letI := D.topology;
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).principalSeries hn).obj)
    (x : σ.Extension) :
    ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).weylTwist hg).scalarValue
        hn (R z v) x =
      (ε.val g.left : ℂ)⁻¹ *
        (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).scalarValue hn v x := by
  let : MeasurableSpace F := borel F
  have : μF.IsAddHaarMeasure := hμF
  obtain ⟨I, hI, hRz⟩ := hR.2 z (by
    intro ij hij
    rw [permutationInversions_one_eq_empty] at hij
    exact absurd hij (Finset.notMem_empty ij))
  have hfac : kpIntertwiningRegularizingFactor ϖ 1
      (kpUnramifiedRootCharacters hϖ P H c hA hσ z) = 1 := by
    rw [kpIntertwiningRegularizingFactor, permutationInversions_one_eq_empty, Finset.prod_empty]
  have hinv : g⁻¹ = inl σ g.left⁻¹ := by
    conv_lhs => rw [eq_inl_of_projection_eq_one hg]
    rw [map_inv]
  rw [hRz, hfac, one_smul, (hI v x).2, eq_kpInversionMeasure hg μF μ hμ,
    integral_kpInversionMeasure_one hn hg μF, hinv,
    KPPrincipalSeriesCharacter.scalarValue_inl_mul hn, map_inv, Units.val_inv_eq_inv_val]

/-- The statement of `IsKPRegularizedIntegralFamily.scalarValue_mul_inl` on unramified
    sections. In the convergence chamber it is the corresponding identity of the standard
    integrals, and both sides are finite Laurent functions of the parameters. -/
private theorem IsKPRegularizedIntegralFamily.scalarValue_mul_inl_section {w : Equiv.Perm (Fin (s + 1))}
    {g : σ.Extension} {hg : projection σ g = GeneralLinear.permutation (s + 1) F w}
    (a : rootsOfUnity n F)
    {hg' : projection σ (g * inl σ a) = GeneralLinear.permutation (s + 1) F w}
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    {μ' : @Measure (kpIntertwiningSubgroup σ D hn (g * inl σ a))
      (kpIntertwiningBorel σ D hn (g * inl σ a))}
    (hμ : IsKPIntertwiningHaarMeasure σ D hn μF w g μ)
    (hμ' : IsKPIntertwiningHaarMeasure σ D hn μF w (g * inl σ a) μ')
    {R : KPUnramifiedIntertwinerFamily hϖ hn P hg}
    {R' : KPUnramifiedIntertwinerFamily hϖ hn P hg'}
    (hR : IsKPRegularizedIntegralFamily hϖ hn P hg H c hA hσ μ R)
    (hR' : IsKPRegularizedIntegralFamily hϖ hn P hg' H c hA hσ μ' R') (z : Fin (s + 1) → ℂˣ)
    (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) :
    ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).weylTwist hg').scalarValue
        hn (R' z (P.unramifiedSectionEquiv hϖ hn z f)) x =
      (ε.val a : ℂ)⁻¹ *
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).weylTwist
          hg).scalarValue hn (R z (P.unramifiedSectionEquiv hϖ hn z f)) x := by
  let : TopologicalSpace σ.Extension := D.topology
  let : MeasurableSpace F := borel F
  have : μF.IsAddHaarMeasure := hμF
  have hn₀ : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  obtain ⟨p, hp⟩ := hR.1 f x
  obtain ⟨p', hp'⟩ := hR'.1 f x
  have hL : IsFiniteLaurentFunction (fun z' => (ε.val a : ℂ)⁻¹ *
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z').weylTwist
        hg).scalarValue hn (R z' (P.unramifiedSectionEquiv hϖ hn z' f)) x) :=
    (IsFiniteLaurentFunction.const _).mul ⟨p, hp⟩
  have hcham : ∀ z' ∈ kpUnramifiedConvergenceChamber hϖ P H c hA hσ w,
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z').weylTwist
        hg').scalarValue hn (R' z' (P.unramifiedSectionEquiv hϖ hn z' f)) x =
      (ε.val a : ℂ)⁻¹ *
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z').weylTwist
          hg).scalarValue hn (R z' (P.unramifiedSectionEquiv hϖ hn z' f)) x := by
    intro z' hz'
    obtain ⟨I, hI, hRz⟩ := hR.2 z' hz'
    obtain ⟨I', hI', hRz'⟩ := hR'.2 z' hz'
    rw [hRz, hRz', Representation.IntertwiningMap.smul_apply,
      Representation.IntertwiningMap.smul_apply]
    rw [KPPrincipalSeriesCharacter.scalarValue_smul_apply, KPPrincipalSeriesCharacter.scalarValue_smul_apply]
    rw [(hI' _ x).2, (hI _ x).2, eq_kpInversionMeasure hg' μF μ' hμ',
      eq_kpInversionMeasure hg μF μ hμ, integral_kpInversionMeasure hg' μF,
      integral_kpInversionMeasure hg μF, mul_left_comm]
    congr 1
    rw [← integral_const_mul]
    congr 1
    funext X
    change _ = (ε.val a : ℂ)⁻¹ * _
    rw [mul_inv_rev, ← map_inv]
    simp only [mul_assoc]
    rw [KPPrincipalSeriesCharacter.scalarValue_inl_mul hn, map_inv, Units.val_inv_eq_inv_val]
  have he := IsFiniteLaurentFunction.eq_of_eqOn_open ⟨p', hp'⟩ hL
    (isOpen_kpUnramifiedConvergenceChamber hϖ P H c hA hσ w)
    (kpUnramifiedConvergenceChamber_nonempty hϖ P H c hA hσ w hn₀) hcham
  exact congrFun he z

/-- Multiplying a lift by a coefficient `a` multiplies the scalar values of the regularized
    family by `ε(a)⁻¹`. In the convergence chamber this is the corresponding identity of the
    standard integrals, and both sides are finite Laurent functions of the parameters. -/
theorem IsKPRegularizedIntegralFamily.scalarValue_mul_inl {w : Equiv.Perm (Fin (s + 1))}
    {g : σ.Extension} {hg : projection σ g = GeneralLinear.permutation (s + 1) F w}
    (a : rootsOfUnity n F)
    {hg' : projection σ (g * inl σ a) = GeneralLinear.permutation (s + 1) F w}
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    {μ' : @Measure (kpIntertwiningSubgroup σ D hn (g * inl σ a))
      (kpIntertwiningBorel σ D hn (g * inl σ a))}
    (hμ : IsKPIntertwiningHaarMeasure σ D hn μF w g μ)
    (hμ' : IsKPIntertwiningHaarMeasure σ D hn μF w (g * inl σ a) μ')
    {R : KPUnramifiedIntertwinerFamily hϖ hn P hg}
    {R' : KPUnramifiedIntertwinerFamily hϖ hn P hg'}
    (hR : IsKPRegularizedIntegralFamily hϖ hn P hg H c hA hσ μ R)
    (hR' : IsKPRegularizedIntegralFamily hϖ hn P hg' H c hA hσ μ' R') (z : Fin (s + 1) → ℂˣ)
    (v : letI := D.topology;
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).principalSeries hn).obj)
    (x : σ.Extension) :
    ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).weylTwist hg').scalarValue
        hn (R' z v) x =
      (ε.val a : ℂ)⁻¹ *
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).weylTwist
          hg).scalarValue hn (R z v) x := by
  obtain ⟨f, hf⟩ := (P.unramifiedSectionEquiv hϖ hn z).surjective v
  rw [← hf]
  exact IsKPRegularizedIntegralFamily.scalarValue_mul_inl_section hϖ hn P H c hA hσ a μF hμF hμ hμ' hR
    hR' z f x

end Central

end Langlands.KazhdanPatterson
