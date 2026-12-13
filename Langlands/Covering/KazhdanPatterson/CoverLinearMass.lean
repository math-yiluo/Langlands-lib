import Langlands.Covering.KazhdanPatterson.CoverInducedMeasures

/-! # The linear local mass calculation with arbitrary normalized parabolic measure -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverInduced

open MeasureTheory Measure HarmonicAnalysis BaseChange GeneralLinear JacquetLanglands
open BaseChange.TwistedVanDijk BaseChange.TwistedLocalDescent

universe u

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact
  parabolic_secondCountable parabolic_locallyCompact
  integralGL_compactSpace integralGL_secondCountable

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n)
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]

/-- The subgroups of integral points in the Levi and radical determine the parabolic measure. -/
theorem parabolic_normalization [MeasurableSpace (B.Levi F)] [BorelSpace (B.Levi F)]
    (ν : Measure (B.parabolic F)) [ν.IsHaarMeasure]
    (hν : ν {p | (p : GeneralLinear n F) ∈ integralGL F n} = 1) :
    ∃ (μM : Measure (B.Levi F)) (μU : Measure (B.unipotentSubgroup F)),
      μM.IsHaarMeasure ∧ μU.IsHaarMeasure ∧
      μM {x | ∀ i, x i ∈ integralGL F (B.size i)} = 1 ∧
      μU {y | (y : GeneralLinear n F) ∈ integralGL F n} = 1 ∧ ν = parabolicHaar B μM μU := by
  have hMOeq : {x : B.Levi F | ∀ i, x i ∈ integralGL F (B.size i)} =
      Set.univ.pi fun i => (integralGL F (B.size i) : Set (GeneralLinear (B.size i) F)) := by
    ext x
    simp
  have hMOc : IsCompact {x : B.Levi F | ∀ i, x i ∈ integralGL F (B.size i)} := by
    rw [hMOeq]
    exact isCompact_univ_pi fun i => isCompact_integralGL (B.size i)
  have hMOo : IsOpen {x : B.Levi F | ∀ i, x i ∈ integralGL F (B.size i)} := by
    rw [hMOeq]
    exact isOpen_set_pi Set.finite_univ fun i _ => isOpen_integralGL (B.size i)
  obtain ⟨μM,hM,hM1⟩ := exists_isHaarMeasure_eq_one hMOc
    (by rw [hMOo.interior_eq]; exact ⟨1, fun i => (integralGL F (B.size i)).one_mem⟩)
  have hK := isCompact_integralGL (E := F) n
  have ho := isOpen_integralGL (E := F) n
  have hUc : IsCompact {y : B.unipotentSubgroup F | (y : GeneralLinear n F) ∈ integralGL F n} :=
    (B.isClosed_unipotentSubgroup F).isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hUo : IsOpen {y : B.unipotentSubgroup F | (y : GeneralLinear n F) ∈ integralGL F n} :=
    ho.preimage continuous_subtype_val
  obtain ⟨μU,hU,hU1⟩ := exists_isHaarMeasure_eq_one hUc
    (by rw [hUo.interior_eq]; exact ⟨1, (integralGL F n).one_mem⟩)
  refine ⟨μM,μU,hM,hU,hM1,hU1,?_⟩
  have := parabolicHaar_isHaarMeasure B μM μU
  have hpo : IsOpen {p : B.parabolic F | (p : GeneralLinear n F) ∈ integralGL F n} :=
    ho.preimage continuous_subtype_val
  refine eq_of_isMulLeftInvariant_of_eq_one _ _ (C := {p : B.parabolic F | (p : GeneralLinear n F) ∈ integralGL F n})
    ((B.isClosed_parabolic F).isClosedEmbedding_subtypeVal.isCompact_preimage hK)
    (by rw [hpo.interior_eq]; exact ⟨1, (integralGL F n).one_mem⟩) hν ?_
  have he : parabolicProduct (R := F) B ⁻¹'
      {p : B.parabolic F | (p : GeneralLinear n F) ∈ integralGL F n} =
      {x : B.Levi F | ∀ i, x i ∈ integralGL F (B.size i)} ×ˢ
        {y : B.unipotentSubgroup F | (y : GeneralLinear n F) ∈ integralGL F n} := by
    ext x
    exact leviEmbedding_mul_mem_integralGL_iff B x.1 x.2
  unfold parabolicHaar
  rw [Measure.map_apply (measurable_parabolicProduct B) hpo.measurableSet, he, Measure.prod_prod,
    hM1, hU1, one_mul]

/-- Local orbital masses on disjoint open sets containing the Levi conjugacy classes. -/
theorem linear_mass {γ : GeneralLinear n F} (hγ : IsRegularSemisimple γ) {l : ℕ}
    {m : Fin l → B.Levi F} (hm : IsLeviClassSystem B γ m)
    (g : Fin l → GeneralLinear n F) (hg : ∀ j, (g j)⁻¹ * γ * g j = B.leviEmbedding F (m j))
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
    (ν : Measure (B.parabolic F)) [ν.IsHaarMeasure]
    (κ : Measure (integralGL F n)) [κ.IsHaarMeasure] [IsProbabilityMeasure κ]
    (hμ : μ (integralGL F n) = 1) (hν : ν {p | (p : GeneralLinear n F) ∈ integralGL F n} = 1) :
    ∃ (S : Fin l → Set (B.Levi F)) (U : Set (GeneralLinear n F)),
      (∀ j, IsOpen (S j)) ∧ (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      (∀ k : GeneralLinear n F, ∀ p : B.parabolic F, (p : GeneralLinear n F) = k * γ * k⁻¹ →
        ∃ j, B.leviProjection F p ∈ S j ∧ k * g j ∈ B.parabolic F) ∧ IsOpen U ∧ γ ∈ U ∧
      ∀ j, ∀ b : SchwartzBruhat (GeneralLinear n F), Function.support b ⊆ U →
        (∫ k : integralGL F n, twistedOrbitalKernel (MonoidHom.id _) ν
          {p | B.leviProjection F p ∈ S j} (fun p => (parabolicHalfModulusNNReal B p : ℝ)) b k ∂κ) =
          relativeDiscriminantWeight B (m j) * ∫ g, b g ∂μ := by
  let _ : MeasurableSpace (B.Levi F) := borel _
  have _ : BorelSpace (B.Levi F) := ⟨rfl⟩
  obtain ⟨μM,μU,hM,hU,hM1,hU1,rfl⟩ := parabolic_normalization B ν hν
  let σ : F ≃ₐ[F] F := 1
  have hE : IsCyclicAlgebra σ 1 := isCyclicAlgebra_one
  have hσ := hE.pow_eq_one
  have hd {r : ℕ} (g : GeneralLinear r F) : cyclicNorm σ 1 g = baseChange F F r g := by
    unfold σ
    rw [cyclicNorm_succ, cyclicNorm_zero, pow_zero, entrywiseAut_one_apply, one_mul]
    apply Units.ext
    ext i j
    simp [baseChange_apply_apply]
  obtain ⟨Ω', hΩ'o, hdΩ', -, hcop, hsep⟩ :=
    exists_windows (l := 1) σ B hγ hm (d := m) (fun j i => hd (m j i)) (fun _ => Set.univ)
      (fun _ => isOpen_univ) (fun _ => Set.mem_univ _)
  set θS := (leviAut σ B).toMonoidHom
  set S : Fin l → Set (B.Levi F) := fun j => twistedConjugacySaturation θS (Ω' j)
  have hSo : ∀ j, IsOpen (S j) := fun j => isOpen_twistedConjugacySaturation θS (hΩ'o j)
  have hSdisj : ∀ j j', j ≠ j' → Disjoint (S j) (S j') := by
    intro j j' hjj
    rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨y, u, hu, hzu⟩ := Set.mem_iUnion.1 hz
    obtain ⟨y', u', hu', hzu'⟩ := Set.mem_iUnion.1 hz'
    apply hsep j j' hjj u hu u' hu'
    have h1 := normCoeffs_twistedConj σ 1 B hσ y u
    have h2 := normCoeffs_twistedConj σ 1 B hσ y' u'
    change normCoeffs σ 1 B (y * u * (θS y)⁻¹) = _ at h1
    change normCoeffs σ 1 B (y' * u' * (θS y')⁻¹) = _ at h2
    rw [← h1, ← h2]
    change normCoeffs σ 1 B (twistedConjugationHomeomorph θS y u) =
      normCoeffs σ 1 B (twistedConjugationHomeomorph θS y' u')
    rw [hzu, hzu']
  choose x hx using hm.1
  have hreg (j : Fin l) : IsRegularSemisimple (B.leviEmbedding F (m j)) := by
    rw [← hx j]
    exact isRegularSemisimple_conj hγ (x j)
  have hD (j : Fin l) := twistedRelativeParabolicDiscriminant_ne_zero_of_cyclicNorm B hE
    (hd (B.leviEmbedding F (m j))) (hreg j)
  choose V hVo hVγ hVmass using fun j => exists_nhds_integral_twistedOrbitalKernel B σ hE μ μM μU κ
    hμ hM1 hU1 (Ω' j) (hΩ'o j) (hcop j) (m j) (hdΩ' j) (hD j) (x j)
  refine ⟨S, ⋂ j, V j, hSo, hSdisj, ?_, isOpen_iInter_of_finite hVo, Set.mem_iInter.mpr ?_, ?_⟩
  · intro k p hp
    have hn : IsNormAssociated σ 1 γ γ := ⟨1, by rw [inv_one, one_mul, mul_one, hd]⟩
    obtain ⟨j,y,hy⟩ := exists_levi_twistedConj_of_parabolic B hE hn hγ hm (d := m)
      (fun j i => hd (m j i)) k⁻¹ p (by
        rw [inv_inv, show entrywiseAut σ n k⁻¹ = k⁻¹ from entrywiseAut_one_apply _]
        exact hp)
    have hps : B.leviProjection F p ∈ S j := by
      have he : B.leviProjection F p = y * m j * (θS y)⁻¹ := by
        rw [← hy]
        change _ = y * (y⁻¹ * B.leviProjection F p * θS y) * (θS y)⁻¹
        group
      rw [he]
      exact twistedConj_mem_twistedConjugacySaturation θS (hdΩ' j) y
    refine ⟨j,hps,?_⟩
    have hmj : B.leviProjection F (B.leviInParabolic F (m j)) ∈ S j := by
      rw [BlockShape.leviProjection_section]
      exact subset_twistedConjugacySaturation θS _ (hdΩ' j)
    apply mem_parabolic_of_twistedConj σ 1 B hσ (Ω' j) (hcop j) hmj hps
    change k * g j * B.leviEmbedding F (m j) * (entrywiseAut σ n (k * g j))⁻¹ = _
    rw [← hg j, hp, show entrywiseAut σ n (k * g j) = k * g j from entrywiseAut_one_apply _]
    group
  · intro j
    have he := hVγ j
    rw [← hx j, show entrywiseAut σ n (x j) = x j from entrywiseAut_one_apply _,
      show x j * ((x j)⁻¹ * γ * x j) * (x j)⁻¹ = γ by group] at he
    exact he
  · intro j b hb
    have h := hVmass j b (hb.trans (Set.iInter_subset V j))
    have he : Matrix.GeneralLinearGroup.map (n := Fin n) (σ : F →+* F) =
        MonoidHom.id (GeneralLinear n F) := by
      apply MonoidHom.ext
      intro y
      exact entrywiseAut_one_apply _
    rw [he, twistedRelativeParabolicDiscriminant_eq_of_cyclicNorm B hE
      (hd (B.leviEmbedding F (m j)))] at h
    exact h

end Langlands.KazhdanPatterson.CoverInduced
