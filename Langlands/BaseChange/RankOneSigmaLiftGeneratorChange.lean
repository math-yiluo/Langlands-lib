import Langlands.BaseChange.RankOneCyclicQuotientMass
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.Representation.GodementJacquet.TateCharacterReduction
import Mathlib.MeasureTheory.Integral.Prod

/-! # Changing the generator of a rank-one σ-lift -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration TraceFormula

attribute [local instance] rankOneCommGroup
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v uV uW

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]

private def rankOneCoboundary (σ : E ≃ₐ[F] E) : GeneralLinear 1 E →* GeneralLinear 1 E where
  toFun g := g⁻¹ * entrywiseAut σ 1 g
  map_one' := by simp
  map_mul' g h := by
    simp [mul_comm, mul_left_comm, mul_assoc]

variable [TopologicalSpace E] [IsTopologicalRing E]

private theorem rankOneCoboundary_range [FiniteDimensional F E]
    {σ : E ≃ₐ[F] E} {l : ℕ} (hσ : IsCyclicAlgebra σ l) :
    Set.range (rankOneCoboundary σ) =
      {g | Units.map (Algebra.norm F : E →* F) (determinant g) = 1} := by
  let N := (Units.map (Algebra.norm F : E →* F)).comp
    (determinant (n := 1) (R := E))
  have hdet (g : GeneralLinear 1 E) :
      determinant (entrywiseAut σ 1 g) = Units.map σ.toMonoidHom (determinant g) :=
    Matrix.GeneralLinearGroup.map_det σ.toRingHom g
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    have hx : N (entrywiseAut σ 1 x) = N x := by
      change Units.map (Algebra.norm F : E →* F) (determinant (entrywiseAut σ 1 x)) =
        Units.map (Algebra.norm F : E →* F) (determinant x)
      rw [hdet]
      exact Units.ext (Algebra.norm_eq_of_algEquiv σ (determinant x : E))
    change N (x⁻¹ * entrywiseAut σ 1 x) = 1
    rw [map_mul, map_inv, hx, inv_mul_cancel]
  · intro hg
    obtain ⟨x, hx⟩ := hσ.exists_unit_div_sigma_eq_of_norm_eq_one (determinant g) hg
    let e := rankOneDeterminantEquiv E
    refine ⟨e.symm x⁻¹, e.injective ?_⟩
    change determinant ((e.symm x⁻¹)⁻¹ * entrywiseAut σ 1 (e.symm x⁻¹)) = determinant g
    rw [map_mul, map_inv, hdet]
    have he (a : Eˣ) : determinant (e.symm a) = a := e.apply_symm_apply a
    simpa only [he, map_inv, inv_inv, ← div_eq_mul_inv] using hx

private def rankOneQuotientCoboundary (σ : E ≃ₐ[F] E) (δ : GeneralLinear 1 E)
    (H : Subgroup (GeneralLinear 1 E)) (hH : H = sigmaCentralizer σ 1 δ) :
    LeftQuotient H → GeneralLinear 1 E :=
  descend H (rankOneCoboundary σ) (fun g x => by
    have hg := (mem_sigmaCentralizer_rankOne σ δ g.val).mp (hH ▸ g.property)
    rw [map_mul, show rankOneCoboundary σ g.val = 1 from by
      change g.val⁻¹ * entrywiseAut σ 1 g.val = 1
      rw [hg, inv_mul_cancel], one_mul])

private theorem rankOneQuotientCoboundary_rightTranslate
    (σ : E ≃ₐ[F] E) (δ : GeneralLinear 1 E)
    (H : Subgroup (GeneralLinear 1 E)) (hH : H = sigmaCentralizer σ 1 δ)
    (g : GeneralLinear 1 E) (q : LeftQuotient H) :
    rankOneQuotientCoboundary σ δ H hH (rightTranslate H g q) =
      rankOneQuotientCoboundary σ δ H hH q * rankOneCoboundary σ g := by
  induction q using Quotient.inductionOn with
  | h x => exact map_mul (rankOneCoboundary σ) x g

private theorem continuous_rankOneQuotientCoboundary [TopologicalSpace F] [IsModuleTopology F E]
    (σ : E ≃ₐ[F] E) (δ : GeneralLinear 1 E)
    (H : Subgroup (GeneralLinear 1 E)) (hH : H = sigmaCentralizer σ 1 δ) :
    Continuous (rankOneQuotientCoboundary σ δ H hH) := by
  apply (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
  have h : Continuous (entrywiseAut σ 1) := (mapContinuous σ.toRingHom
    (IsModuleTopology.continuous_of_linearMap σ.toLinearEquiv.toLinearMap)).continuous
  exact continuous_inv.mul h

section Concordance

variable [TopologicalSpace F] [IsTopologicalRing F] [IsModuleTopology F E]
  [MeasurableSpace (GeneralLinear 1 F)] [BorelSpace (GeneralLinear 1 F)]
  [MeasurableSpace (GeneralLinear 1 E)] [BorelSpace (GeneralLinear 1 E)]
  [FiniteDimensional F E]
  {σ τ : E ≃ₐ[F] E} {l : ℕ} {μF : Measure (GeneralLinear 1 F)}
  {μE : Measure (GeneralLinear 1 E)} {δ : GeneralLinear 1 E} {γ : GeneralLinear 1 F}
  {H : Subgroup (GeneralLinear 1 E)}

omit [IsTopologicalRing F] [MeasurableSpace (GeneralLinear 1 F)] [BorelSpace (GeneralLinear 1 F)] in
private theorem integral_rankOneQuotientCoboundary_eq
    (hσ : IsCyclicAlgebra σ l) (hτ : IsCyclicAlgebra τ l)
    (hHσ : H = sigmaCentralizer σ 1 δ) (hHτ : H = sigmaCentralizer τ 1 δ)
    (hK : IsCompact (Set.univ : Set (LeftQuotient H)))
    (μH : Measure H) [μH.IsMulRightInvariant] (ν : Measure (LeftQuotient H))
    (hν : IsCompatible H μE μH ν) {φ : GeneralLinear 1 E → ℂ} (hφ : Continuous φ) :
    (∫ q, φ (δ * rankOneQuotientCoboundary σ δ H hHσ q) ∂ν) =
      ∫ q, φ (δ * rankOneQuotientCoboundary τ δ H hHτ q) ∂ν := by
  let Q := LeftQuotient H
  let : CompactSpace Q := ⟨hK⟩
  let : ν.Regular := hν.regular
  let dσ := rankOneQuotientCoboundary σ δ H hHσ
  let dτ := rankOneQuotientCoboundary τ δ H hHτ
  have himage : Set.range (rankOneCoboundary σ) = Set.range (rankOneCoboundary τ) :=
    (rankOneCoboundary_range hσ).trans (rankOneCoboundary_range hτ).symm
  have htranslate (θ : E ≃ₐ[F] E) (hH : H = sigmaCentralizer θ 1 δ)
      (a : GeneralLinear 1 E) (ha : a ∈ Set.range (rankOneCoboundary θ)) :
      (∫ q : Q, φ (δ * (rankOneQuotientCoboundary θ δ H hH q * a)) ∂ν) =
        ∫ q : Q, φ (δ * rankOneQuotientCoboundary θ δ H hH q) ∂ν := by
    obtain ⟨g, rfl⟩ := ha
    simp_rw [← rankOneQuotientCoboundary_rightTranslate θ δ H hH g]
    exact (hν.right_invariant g).integral_comp
      (rightTranslate H g).toMeasurableEquiv.measurableEmbedding
      (fun q => φ (δ * rankOneQuotientCoboundary θ δ H hH q))
  have hmem (θ : E ≃ₐ[F] E) (hH : H = sigmaCentralizer θ 1 δ) (q : Q) :
      rankOneQuotientCoboundary θ δ H hH q ∈ Set.range (rankOneCoboundary θ) := by
    induction q using Quotient.inductionOn with
    | h g => exact ⟨g, rfl⟩
  let B (x y : Q) := φ (δ * (dσ x * dτ y))
  have hB₁ (x : Q) : (∫ y, B x y ∂ν) = ∫ y, φ (δ * dτ y) ∂ν := by
    have hx := himage ▸ hmem σ hHσ x
    simpa only [B, mul_comm (dσ x)] using htranslate τ hHτ (dσ x) hx
  have hB₂ (y : Q) : (∫ x, B x y ∂ν) = ∫ x, φ (δ * dσ x) ∂ν :=
    htranslate σ hHσ (dτ y) (himage.symm ▸ hmem τ hHτ y)
  have hcont : Continuous (Function.uncurry B) :=
    hφ.comp (continuous_const.mul
      (((continuous_rankOneQuotientCoboundary σ δ H hHσ).comp continuous_fst).mul
        ((continuous_rankOneQuotientCoboundary τ δ H hHτ).comp continuous_snd)))
  have hswap := integral_integral_swap_of_hasCompactSupport (μ := ν) (ν := ν) (f := B) hcont
    (HasCompactSupport.of_compactSpace (Function.uncurry B))
  have hmass := hν.measure_pos_lt_top hK isOpen_univ Set.univ_nonempty
  have hreal : (ν Set.univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hmass.1.ne', hmass.2.ne⟩
  apply smul_right_injective ℂ hreal
  calc
    (ν Set.univ).toReal • (∫ x, φ (δ * dσ x) ∂ν) =
        ∫ y : Q, (∫ x, B x y ∂ν) ∂ν :=
      (integral_const _).symm.trans (integral_congr_ae (ae_of_all ν fun y => (hB₂ y).symm))
    _ = ∫ x : Q, (∫ y, B x y ∂ν) ∂ν := hswap.symm
    _ = (ν Set.univ).toReal • (∫ y, φ (δ * dτ y) ∂ν) :=
      (integral_congr_ae (ae_of_all ν hB₁)).trans (integral_const _)

omit [IsModuleTopology F E] [FiniteDimensional F E] in
private theorem concordAt_rankOne_iff (θ : E ≃ₐ[F] E) (hH : H = sigmaCentralizer θ 1 δ)
    (hN : IsNormAssociated θ l δ γ) (φ : GeneralLinear 1 E → ℂ) (f : GeneralLinear 1 F → ℂ) :
    ConcordAt θ l μF μE φ f δ γ ↔
      ∀ (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
        (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
        (ν : Measure (LeftQuotient H)) (νγ : Measure (LeftQuotient (glCentralizer γ))),
        IsCompatible H μE μH ν →
        IsCompatible (glCentralizer γ) μF μγ νγ →
        Measure.map Subtype.val μH =
          Measure.map (fun t : glCentralizer γ => baseChange F E 1 t.val) μγ →
        (∫ q, φ (δ * rankOneQuotientCoboundary θ δ H hH q) ∂ν) =
          orbitalIntegral γ νγ f := by
  subst H
  have hmeas (μH : Measure (sigmaCentralizer θ 1 δ)) (μγ : Measure (glCentralizer γ)) :
      IsAssociatedMeasure θ l δ γ μH μγ ↔
        Measure.map Subtype.val μH =
          Measure.map (fun t : glCentralizer γ => baseChange F E 1 t.val) μγ := by
    obtain ⟨x, hx⟩ := hN
    unfold IsAssociatedMeasure
    simp only [rankOne_inv_mul_mul_eq]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h =>
      ⟨x, by simpa only [rankOne_inv_mul_mul_eq] using hx, h⟩⟩
  have horbit (ν : Measure (LeftQuotient (sigmaCentralizer θ 1 δ))) :
      sigmaOrbitalIntegral θ 1 δ ν φ =
        ∫ q, φ (δ * rankOneQuotientCoboundary θ δ _ rfl q) ∂ν := by
    unfold sigmaOrbitalIntegral twistedOrbitalIntegral
    congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      change φ (g⁻¹ * δ * entrywiseAut θ 1 g) = φ (δ * (g⁻¹ * entrywiseAut θ 1 g))
      rw [mul_comm g⁻¹ δ, mul_assoc]
  simp only [ConcordAt, hmeas, horbit]

private theorem areConcordant_rankOne_of_changeGenerator
    (hσ : IsCyclicAlgebra σ l) (hτ : IsCyclicAlgebra τ l)
    (hK : ∀ δ : GeneralLinear 1 E,
      IsCompact (Set.univ : Set (LeftQuotient (sigmaCentralizer τ 1 δ))))
    {φ : GeneralLinear 1 E → ℂ} (hφ : Continuous φ) {f : GeneralLinear 1 F → ℂ}
    (h : AreConcordant τ l μF μE φ f) : AreConcordant σ l μF μE φ f := by
  have hnorm (δ : GeneralLinear 1 E) (γ : GeneralLinear 1 F) :
      IsNormAssociated σ l δ γ ↔ IsNormAssociated τ l δ γ :=
    (hσ.isNormAssociated_rankOne_iff δ γ).trans (hτ.isNormAssociated_rankOne_iff δ γ).symm
  refine ⟨fun γ hreg hnot => h.1 γ hreg (fun ⟨δ, hd⟩ => hnot ⟨δ, (hnorm δ γ).mpr hd⟩),
    fun δ γ hN hreg => ?_⟩
  have hH := (hτ.sigmaCentralizer_rankOne_eq_range δ).trans
    (hσ.sigmaCentralizer_rankOne_eq_range δ).symm
  have hNτ := (hnorm δ γ).mp hN
  apply (concordAt_rankOne_iff σ hH hN φ f).mpr
  intro μH _ _ μγ _ _ ν νγ hν hνγ hμ
  rw [integral_rankOneQuotientCoboundary_eq hσ hτ hH rfl (hK δ) μH ν hν hφ]
  exact (concordAt_rankOne_iff τ rfl hNτ φ f).mp (h.2 δ γ hNτ hreg)
    μH μγ ν νγ hν hνγ hμ

end Concordance

section Lift

variable [TopologicalSpace F] [IsTopologicalRing F] [IsModuleTopology F E]
  [ValuativeRel E] [IsNonarchimedeanLocalField E] [CharZero E] [FiniteDimensional F E]
  [T2Space (GeneralLinear 1 F)] [LocallyCompactSpace (GeneralLinear 1 F)]
  [TotallyDisconnectedSpace (GeneralLinear 1 F)]
  [T2Space (GeneralLinear 1 E)] [LocallyCompactSpace (GeneralLinear 1 E)]
  [TotallyDisconnectedSpace (GeneralLinear 1 E)]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- For a rank-one lift, the same underlying linear intertwiner and the same
constant give a lift for any other generator of the cyclic Galois group. -/
theorem rankOneSigmaLift_changeGenerator
    {σ τ : E ≃ₐ[F] E} {l : ℕ} (hσ : IsCyclicAlgebra σ l) (hτ : IsCyclicAlgebra τ l)
    {π : Representation ℂ (GeneralLinear 1 F) V} {hπ : IsAdmissible π}
    {ρ : Representation ℂ (GeneralLinear 1 E) W} {hρ : IsAdmissible ρ}
    (hiρ : ρ.IsIrreducible) {A : SigmaIntertwiner σ 1 ρ} {c : ℂ}
    (hA : IsSigmaLift σ l π hπ ρ hρ A c) :
    ∃ A' : SigmaIntertwiner τ 1 ρ, A'.toLinearMap = A.toLinearMap ∧
      IsSigmaLift τ l π hπ ρ hρ A' c := by
  obtain ⟨η, ⟨e⟩⟩ := GodementJacquet.exists_tateCharacterModel ρ hρ hiρ
  have hscalar (g : GeneralLinear 1 E) (x : W) :
      ρ g x = (η (determinant g) : ℂ) • x := by
    apply e.toLinearEquiv.injective
    rw [map_smul]
    exact LinearMap.congr_fun (e.isIntertwining' g) x
  have hcomm (g : GeneralLinear 1 E) : A.toLinearMap ∘ₗ ρ g = ρ g ∘ₗ A.toLinearMap := by
    ext x
    simp only [LinearMap.comp_apply, hscalar, map_smul]
  have hfixσ (g : GeneralLinear 1 E) : ρ (entrywiseAut σ 1 g) = ρ g := by
    ext x
    have hx := LinearMap.congr_fun ((A.comp_apply_eq g).symm.trans (hcomm g)) (A.toLinearEquiv.symm x)
    simp only [LinearMap.comp_apply] at hx
    change ρ (entrywiseAut σ 1 g) (A.toLinearEquiv (A.toLinearEquiv.symm x)) =
      ρ g (A.toLinearEquiv (A.toLinearEquiv.symm x)) at hx
    simpa only [LinearEquiv.apply_symm_apply] using hx
  have hfixτ (g : GeneralLinear 1 E) : ρ (entrywiseAut τ 1 g) = ρ g := by
    have himage := (rankOneCoboundary_range hτ).trans (rankOneCoboundary_range hσ).symm
    obtain ⟨x, hx⟩ : rankOneCoboundary τ g ∈ Set.range (rankOneCoboundary σ) :=
      himage ▸ (show rankOneCoboundary τ g ∈ Set.range (rankOneCoboundary τ) from ⟨g, rfl⟩)
    have hx₁ : ρ (rankOneCoboundary σ x) = 1 := by
      change ρ (x⁻¹ * entrywiseAut σ 1 x) = 1
      rw [map_mul, hfixσ, ← map_mul, inv_mul_cancel, map_one]
    calc
      ρ (entrywiseAut τ 1 g) = ρ (g * rankOneCoboundary τ g) := by
        change ρ (entrywiseAut τ 1 g) = ρ (g * (g⁻¹ * entrywiseAut τ 1 g))
        rw [mul_inv_cancel_left]
      _ = ρ g := by rw [← hx, map_mul, hx₁, mul_one]
  let A' : SigmaIntertwiner τ 1 ρ := Representation.Equiv.mk A.toLinearEquiv (fun g => by
    change A.toLinearMap ∘ₗ ρ g = ρ (entrywiseAut τ 1 g) ∘ₗ A.toLinearMap
    rw [hfixτ, hcomm])
  refine ⟨A', rfl, hA.1, ?_⟩
  let : MeasurableSpace (GeneralLinear 1 F) := borel _
  let : BorelSpace (GeneralLinear 1 F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear 1 E) := borel _
  let : BorelSpace (GeneralLinear 1 E) := ⟨rfl⟩
  intro μF _ μE _ φ f h
  have hK (δ : GeneralLinear 1 E) :
      IsCompact (Set.univ : Set (LeftQuotient (sigmaCentralizer τ 1 δ))) := by
    let : Fact (CharZeroLocalField.residueChar E).Prime := CharZeroLocalField.fact_residueChar_prime E
    let : Algebra F (CharZeroLocalField.padicField E).Carrier := (inferInstance : Algebra F E)
    exact isCompact_rankOneTwistedCentralizerQuotient (CharZeroLocalField.topologicalData E) τ δ
  exact hA.2 μF μE φ f (areConcordant_rankOne_of_changeGenerator hσ hτ hK φ.continuous h)

end Lift

end Langlands.BaseChange
