import Langlands.Global.Arithmetic.HenniartCyclicCommonBaseRealizationAuxiliaryStatement
import Langlands.Global.Arithmetic.HenniartCommonBaseRealizationProof
import Langlands.Global.Arithmetic.HenniartCompletionConjugation
import Langlands.Global.Arithmetic.HarrisPlaceFromEmbedding
import Langlands.ClassFieldTheory.Local.ExtensionFieldTransport

/-! # Common CM bases with completion at the auxiliary place

The common rational CM model gives the two distinguished completions. A central
automorphism of the model restricts to both CM bases and transports the cyclic
extension to the auxiliary place of each lower paired configuration. -/

set_option autoImplicit false

noncomputable section

universe uK

namespace Langlands.Global

open NumberField IsDedekindDomain CMRealization FieldRealization GeneralPosition Harris
open AdelicFunctoriality CompletionPadic Weil.Local Henniart.Numerical LocalFactor.CommonClosure
open LocalClassField

section LocalModel

private theorem exists_commonLocalGaloisExtension {p : ℕ} [Fact p.Prime]
    (S : CyclicPrimeStep.{uK} p) (B : Extension S.base) (T : Extension S.top) :
    letI := S.algebra
    ∃ (Ω : Type uK) (_ : Field Ω) (_ : CharZero Ω) (_ : Algebra (Padic p) Ω)
      (_ : FiniteDimensional (Padic p) Ω) (_ : IsGalois (Padic p) Ω)
      (_ : Algebra S.base.Carrier Ω) (_ : Algebra S.top.Carrier Ω)
      (_ : Algebra (galoisClosure S.base B).field Ω)
      (_ : Algebra (galoisClosure S.top T).field Ω),
      IsScalarTower (Padic p) S.base.Carrier Ω ∧ IsScalarTower (Padic p) S.top.Carrier Ω ∧
      IsScalarTower S.base.Carrier S.top.Carrier Ω ∧
      IsScalarTower S.base.Carrier (galoisClosure S.base B).field Ω ∧
      IsScalarTower S.top.Carrier (galoisClosure S.top T).field Ω := by
  let := S.algebra
  have := extensionAlgebra_isScalarTower S.base S.top S.embedding
  have := extensionAlgebra_finiteDimensional S.base S.top S.embedding
  let baseClosure := (galoisClosure S.base B).field
  let topClosure := (galoisClosure S.top T).field
  let : Algebra S.base.Carrier topClosure :=
    ((algebraMap S.top.Carrier topClosure).comp S.embedding.toRingHom).toAlgebra
  let : Module S.base.Carrier topClosure := Algebra.toModule
  have : IsScalarTower S.base.Carrier S.top.Carrier topClosure :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional S.base.Carrier topClosure :=
    FiniteDimensional.trans S.base.Carrier S.top.Carrier topClosure
  let embedTop : topClosure →ₐ[S.base.Carrier] AlgebraicClosure S.base.Carrier :=
    { toRingHom := (extensionClosureEquiv S.base S.top S.embedding).symm.toRingHom.comp
        topClosure.subtype
      commutes' := fun x => extensionFieldEmbedding_comp S.base S.top S.embedding x }
  have : FiniteDimensional S.base.Carrier embedTop.fieldRange :=
    embedTop.equivFieldRange.toLinearEquiv.finiteDimensional
  let C : Extension S.base := ⟨baseClosure ⊔ embedTop.fieldRange, inferInstance⟩
  let : Algebra (Padic p) C.field := (C.asPadicField (p := p)).algebra
  obtain ⟨Ω, _, _, _, _, _, _, _⟩ := exists_galois_extension (C.asPadicField (p := p))
  let jBase : baseClosure →ₐ[S.base.Carrier] C.field := IntermediateField.inclusion le_sup_left
  let jTop : topClosure →ₐ[S.base.Carrier] C.field :=
    (IntermediateField.inclusion le_sup_right).comp embedTop.rangeRestrict
  let : Algebra baseClosure Ω :=
    ((algebraMap C.field Ω).comp jBase.toRingHom).toAlgebra
  let : Algebra topClosure Ω :=
    ((algebraMap C.field Ω).comp jTop.toRingHom).toAlgebra
  let : Algebra S.base.Carrier Ω :=
    ((algebraMap baseClosure Ω).comp (algebraMap S.base.Carrier baseClosure)).toAlgebra
  let : Algebra S.top.Carrier Ω :=
    ((algebraMap topClosure Ω).comp (algebraMap S.top.Carrier topClosure)).toAlgebra
  have : IsScalarTower S.base.Carrier S.top.Carrier Ω :=
    IsScalarTower.of_algebraMap_eq fun x =>
      congrArg (algebraMap C.field Ω) ((jBase.commutes x).trans (jTop.commutes x).symm)
  have : IsScalarTower (Padic p) S.base.Carrier Ω :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply (Padic p) C.field Ω]
      exact congrArg (algebraMap C.field Ω)
        (jBase.commutes (algebraMap (Padic p) S.base.Carrier x)).symm
  have : IsScalarTower (Padic p) S.top.Carrier Ω :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply (Padic p) S.base.Carrier Ω,
        IsScalarTower.algebraMap_apply (Padic p) S.base.Carrier S.top.Carrier,
        IsScalarTower.algebraMap_apply S.base.Carrier S.top.Carrier Ω]
  exact ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, IsScalarTower.of_algebraMap_eq fun _ => rfl,
    IsScalarTower.of_algebraMap_eq fun _ => rfl⟩

end LocalModel

section CMModel

variable {p : ℕ} [Fact p.Prime] (Ω : Type uK) [Field Ω] [CharZero Ω]
  [Algebra (Padic p) Ω] [FiniteDimensional (Padic p) Ω] [IsGalois (Padic p) Ω]
  (K : PadicField.{uK} p) [Algebra K.Carrier Ω] [IsScalarTower (Padic p) K.Carrier Ω]

private theorem isCMField_cmModelField :
    letI := (cmModelEmbedding p Ω).toRingHom.toAlgebra
    IsCMField (modelField p Ω (cmModel p Ω) K.Carrier) := by
  let := (cmModelEmbedding p Ω).toRingHom.toAlgebra
  have hx : sqrtNeg p Ω ∈ modelField p Ω (cmModel p Ω) K.Carrier :=
    mem_modelField_of_padic p Ω (cmModel p Ω) K.Carrier (cmModelEmbedding_sqrtNeg p Ω)
  exact isCMField_of_sq_neg (M := cmModel p Ω)
    (modelField_central p Ω (cmModel p Ω) K.Carrier (conjQ (cmModel p Ω)) conjQ_central)
    (negSq_neg p) (x := ⟨sqrtNeg p Ω, hx⟩)
    ((algebraMap (modelField p Ω (cmModel p Ω) K.Carrier) (cmModel p Ω)).injective (by
      rw [map_pow, ← IsScalarTower.algebraMap_apply]
      exact sqrtNeg_sq p Ω))

/-- The CM preimage of a local field contains `sqrtPos`, a square root of the positive
rational number `posSq`, which is not a square; so it has even real degree. -/
private theorem hasEvenRealDegree_cmModelField :
    letI := (cmModelEmbedding p Ω).toRingHom.toAlgebra
    HasEvenRealDegree (modelField p Ω (cmModel p Ω) K.Carrier) := by
  let := (cmModelEmbedding p Ω).toRingHom.toAlgebra
  have hx : sqrtPos p Ω ∈ modelField p Ω (cmModel p Ω) K.Carrier :=
    mem_modelField_of_padic p Ω (cmModel p Ω) K.Carrier (cmModelEmbedding_sqrtPos p Ω)
  have hns : ¬ IsSquare (posSq p Ω) := fun ⟨r, hr⟩ =>
    posSq_not_isSquare p Ω ⟨algebraMap ℚ _ r, by rw [hr, map_mul]⟩
  exact hasEvenRealDegree_of_sq_pos (posSq_pos p Ω) hns (x := ⟨sqrtPos p Ω, hx⟩)
    ((algebraMap (modelField p Ω (cmModel p Ω) K.Carrier) (cmModel p Ω)).injective (by
      rw [map_pow, ← IsScalarTower.algebraMap_apply]
      exact sqrtPos_sq p Ω))

private theorem hasCommonBaseConfigurations_cmModelField (B : Extension K)
    [Algebra (galoisClosure K B).field Ω] [IsScalarTower K.Carrier (galoisClosure K B).field Ω] :
    letI := (cmModelEmbedding p Ω).toRingHom.toAlgebra
    letI := isCMField_cmModelField Ω K
    ∀ (v : FinitePlace (modelField p Ω (cmModel p Ω) K.Carrier))
      (ι : FiniteCompletion _ v ≃+* K.Carrier),
      (∀ a : 𝓞 (modelField p Ω (cmModel p Ω) K.Carrier),
        a ∈ v.asIdeal ↔ K.canonicalNorm (baseEmbedding p Ω (cmModel p Ω) K.Carrier a) < 1) →
      (∀ x : modelField p Ω (cmModel p Ω) K.Carrier,
        ι (algebraMap _ (FiniteCompletion _ v) x) = baseEmbedding p Ω (cmModel p Ω) K.Carrier x) →
      HasCommonBaseConfigurations K B v ι := by
  let := (cmModelEmbedding p Ω).toRingHom.toAlgebra
  have := isCMField_cmModelField Ω K
  intro v ι hv hι B' hB'
  obtain ⟨D, L, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, K₀, P, Ps, φ, φs, θ, hconf, hP, hEmb⟩ :=
    pairedPlaceConfiguration_of_le K B Ω (cmModel p Ω) (cmModelEmbedding_adjoin p Ω)
      (negSq_neg p) (posSq_pos p Ω) (negSq_isSquare p) (sqrtNeg_sq p Ω) (sqrtPos_sq p Ω)
      (cmModelEmbedding_sqrtNeg p Ω) (cmModelEmbedding_sqrtPos p Ω) (flipPos p Ω)
      (flipPos_central p Ω) (flipPos_sqrtNeg p Ω) (flipPos_sqrtPos p Ω) B' hB'
  refine ⟨D, L, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, K₀, P, Ps, φ, φs, θ, hconf, ?_, ?_⟩
  · exact HeightOneSpectrum.ext (Ideal.ext fun a => (hP a).trans (hv a).symm)
  · intro x
    rw [hEmb, hι]

end CMModel

private theorem residuePrime_of_norm {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)
    {F : Type} [Field F] [NumberField F] (v : FinitePlace F) (j : F →+* K.Carrier)
    (hv : ∀ a : 𝓞 F, a ∈ v.asIdeal ↔ K.canonicalNorm (j a) < 1) :
    residuePrime v = p := by
  apply residuePrime_eq_of_natCast_mem
  rw [hv]
  change K.canonicalNorm (j (algebraMap (𝓞 F) F (p : 𝓞 F))) < 1
  rw [map_natCast, map_natCast, K.canonicalNorm_prime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

set_option maxHeartbeats 600000 in
/-- Realize both fields of the given cyclic local step in a common CM model, with the
lower paired configurations also carrying the upper completion at the auxiliary place. -/
theorem henniartCyclicCommonBaseRealizationAuxiliary :
    HenniartCyclicCommonBaseRealizationAuxiliaryStatement.{uK} := by
  intro p hp S B T
  let := S.algebra
  have := S.isGalois
  have := extensionAlgebra_isScalarTower S.base S.top S.embedding
  have := extensionAlgebra_finiteDimensional S.base S.top S.embedding
  obtain ⟨Ω, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := exists_commonLocalGaloisExtension S B T
  let N := cmModel p Ω
  let : Algebra N Ω := (cmModelEmbedding p Ω).toRingHom.toAlgebra
  let L := S.base.Carrier
  let M := S.top.Carrier
  let F := modelField p Ω N L
  let E := topModel p Ω N L M
  have : IsCMField F := isCMField_cmModelField Ω S.base
  have : IsCMField E := isCMField_cmModelField Ω S.top
  have hN : IntermediateField.adjoin (Padic p) (Set.range (algebraMap N Ω)) = ⊤ :=
    cmModelEmbedding_adjoin p Ω
  have : IsGalois F E := isGalois_topModel p Ω N L M hN
  let := S.base.canonicalNormedField
  let := S.top.canonicalNormedField
  let := S.base.canonicalNormedAlgebra
  let := S.top.canonicalNormedAlgebra
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra (Padic p)
  have : IsUltrametricDist M := IsUltrametricDist.of_normedAlgebra (Padic p)
  have : CompleteSpace L := FiniteDimensional.complete (Padic p) L
  have : CompleteSpace M := FiniteDimensional.complete (Padic p) M
  let jF : F →+* L := baseEmbedding p Ω N L
  let jE : E →+* M := topEmbedding p Ω N L M
  have hdF : DenseRange jF := denseRange_of_adjoin_eq_top p _ (adjoin_range_baseEmbedding p Ω N L hN)
  have hdE : DenseRange jE := denseRange_of_adjoin_eq_top p _ (adjoin_range_topEmbedding p Ω N L M hN)
  have hcomp : ∀ x : F, jE (algebraMap F E x) = algebraMap L M (jF x) :=
    topEmbedding_algebraMap p Ω N L M
  have hnorm : ∀ x : L, ‖algebraMap L M x‖ = ‖x‖ := canonicalNorm_map S.base S.top S.embedding
  let v := densePrime jF hdF
  let w := densePrime jE hdE
  have hwv : w.asIdeal.LiesOver v.asIdeal := liesOver_densePrime jF hdF jE hdE hnorm hcomp
  obtain ⟨ι, hι, hιs, hιF⟩ := exists_densePrime_completion jF hdF
  obtain ⟨κ, hκ, hκs, hκE⟩ := exists_densePrime_completion jE hdE
  obtain ⟨θ, hθ⟩ := exists_galoisEquiv p Ω N L M hN
  have hinv (σ : E ≃ₐ[F] E) (x : E) : ‖jE (σ x)‖ = ‖jE x‖ := by
    change ‖topEmbedding p Ω N L M (σ x)‖ = _
    rw [← hθ]
    exact canonicalNorm_map S.top S.top ((θ σ).restrictScalars (Padic p)).toAlgHom (jE x)
  have huniq := prime_unique_of_norm_invariant jE w (mem_densePrime jE hdE) hinv v
  have hsquare (x : FiniteCompletion F v) :
      κ (FiniteExtension.completionMap v w x) = S.embedding (ι x) :=
    completionMap_comm v w (extension_isometry S.base S.top S.embedding).continuous
      jF jE hcomp ι κ hι hκ hιF hκE x
  have hjE (x : E) : jE x = baseEmbedding p Ω N M x := by
    apply (algebraMap M Ω).injective
    exact (algebraMap_topEmbedding p Ω N L M x).trans (algebraMap_baseEmbedding p Ω N M x).symm
  let Taux := extensionFiniteIntermediate S.base S.top S.embedding
  let e := extensionIntermediateFieldEquiv S.base S.top S.embedding
  have hGalois : IsGalois L Taux.field := IsGalois.of_algEquiv e
  have hCyclic : IsCyclic (Taux.field ≃ₐ[L] Taux.field) := by
    have hcard := Nat.card_congr (AlgEquiv.autCongr e).toEquiv
    let : Fact (Nat.card (M ≃ₐ[L] M)).Prime := ⟨S.card_prime⟩
    exact isCyclic_of_prime_card hcard.symm
  refine ⟨F, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, v, ⟨w, hwv⟩, ι, κ, Taux,
    finrank_topModel p Ω N L M hN, fun w' => Subtype.ext (huniq w'.1 w'.2),
    residuePrime_of_norm S.base v jF (mem_densePrime jF hdF),
    residuePrime_of_norm S.top w jE (mem_densePrime jE hdE),
    ?_, ?_, ?_, ?_, hsquare, ?_, ?_, hasEvenRealDegree_cmModelField Ω S.base,
    hGalois, hCyclic, extensionIntermediateField_finrank S.base S.top S.embedding, ⟨e⟩⟩
  · rw [← S.base.canonicalTopologicalData_topology, S.base.canonicalTopologicalData_normTopology]
    exact hι
  · rw [← S.base.canonicalTopologicalData_topology, S.base.canonicalTopologicalData_normTopology]
    exact hιs
  · rw [← S.top.canonicalTopologicalData_topology, S.top.canonicalTopologicalData_normTopology]
    exact hκ
  · rw [← S.top.canonicalTopologicalData_topology, S.top.canonicalTopologicalData_normTopology]
    exact hκs
  · intro B' hB'
    obtain ⟨D, Dnormal, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, K₀, P, Ps, φ, φs, θ₀,
      hconf, hPv, hPj, ⟨t, ht, hPsv, hPsj⟩, jD, hjD⟩ :=
      pairedPlaceConfiguration_of_le_withAuxiliary S.base B Ω N hN
        (negSq_neg p) (posSq_pos p Ω) (negSq_isSquare p) (sqrtNeg_sq p Ω) (sqrtPos_sq p Ω)
        (cmModelEmbedding_sqrtNeg p Ω) (cmModelEmbedding_sqrtPos p Ω) (flipPos p Ω)
        (flipPos_central p Ω) (flipPos_sqrtNeg p Ω) (flipPos_sqrtPos p Ω) B' hB'
    refine ⟨D, Dnormal, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, K₀, P, Ps, φ, φs, θ₀,
      hconf, HeightOneSpectrum.ext (Ideal.ext fun a => (hPv a).trans (mem_densePrime jF hdF a).symm),
      fun x => (hPj x).trans (hιF x).symm, ?_, ?_⟩
    · obtain ⟨tE, htE⟩ := exists_restrict (flipPos p Ω)
        (topModel_central p Ω N L M (flipPos p Ω) (flipPos_central p Ω))
      have htower (x : F) : tE (algebraMap F E x) = algebraMap F E (t x) := by
        apply (algebraMap E N).injective
        calc
          algebraMap E N (tE (algebraMap F E x)) =
              flipPos p Ω (algebraMap E N (algebraMap F E x)) := htE _
          _ = flipPos p Ω (algebraMap F N x) :=
            congrArg (flipPos p Ω) (IsScalarTower.algebraMap_apply F E N x).symm
          _ = algebraMap F N (t x) := (ht x).symm
          _ = algebraMap E N (algebraMap F E (t x)) := IsScalarTower.algebraMap_apply F E N (t x)
      let jsF := jF.comp t.toRingHom
      let jsE := jE.comp tE.toRingHom
      have hdFs : DenseRange jsF := by
        change Dense (Set.range (jF.comp t.toRingHom))
        rw [range_comp_ringEquiv]
        exact hdF
      have hdEs : DenseRange jsE := by
        change Dense (Set.range (jE.comp tE.toRingHom))
        rw [range_comp_ringEquiv]
        exact hdE
      have hcomps (x : F) : jsE (algebraMap F E x) = algebraMap L M (jsF x) := by
        change jE (tE (algebraMap F E x)) = algebraMap L M (jF (t x))
        rw [htower, hcomp]
      have hsF : Ps.v = densePrime jsF hdFs :=
        HeightOneSpectrum.ext (Ideal.ext fun a => (hPsv a).trans (mem_densePrime jsF hdFs a).symm)
      have hvs : Ps.v = finitePlaceEquiv t v :=
        HeightOneSpectrum.ext (Ideal.ext fun a => (hPsv a).trans
          (mem_finitePlaceEquiv_iff t jF S.base.canonicalNorm (mem_densePrime jF hdF) a).symm)
      have huniqS : HasUniquePlaceAbove E Ps.v := by
        rw [hvs]
        exact hasUniquePlaceAbove_finitePlaceEquiv t tE htower (fun w₁ w₂ hw₁ hw₂ =>
          (huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)
      let ws := densePrime jsE hdEs
      have hws : ws.asIdeal.LiesOver Ps.v.asIdeal := by
        rw [hsF]
        exact liesOver_densePrime jsF hdFs jsE hdEs hnorm hcomps
      obtain ⟨κs, hκs₁, hκs₂, hκsE⟩ := exists_densePrime_completion jsE hdEs
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hQ, _⟩ := hconf
      have hPscont : @Continuous _ _ _ S.base.canonicalTopology Ps.iso :=
        (hQ Ps (by simp)).2.1
      rw [← S.base.canonicalTopologicalData_topology, S.base.canonicalTopologicalData_normTopology]
        at hPscont
      have hsq (x : FiniteCompletion F Ps.v) :
          κs (FiniteExtension.completionMap Ps.v ws x) = algebraMap L M (Ps.iso x) :=
        completionMap_comm Ps.v ws (extension_isometry S.base S.top S.embedding).continuous
          jsF jsE hcomps Ps.iso κs hPscont hκs₁ hPsj hκsE x
      let := (Taux.asPadicField (p := p)).algebra
      let := (fieldData S.base Taux).topology
      let := S.top.canonicalTopologicalData.topology
      let eTop := extensionIntermediateContinuousAlgEquiv S.base S.top S.embedding
      have hκs₁' : @Continuous _ _ _ S.top.canonicalTopologicalData.topology κs := by
        rw [S.top.canonicalTopologicalData_normTopology]
        exact hκs₁
      have hκs₂' : @Continuous _ _ S.top.canonicalTopologicalData.topology _ κs.symm := by
        rw [S.top.canonicalTopologicalData_normTopology]
        exact hκs₂
      refine ⟨⟨ws, hws⟩, κs.trans eTop.toRingEquiv,
        fun ws' => Subtype.ext (huniqS _ _ ws'.2 hws),
        eTop.continuous.comp hκs₁', hκs₂'.comp eTop.continuous_invFun, ?_⟩
      intro x
      change e (κs (FiniteExtension.completionMap Ps.v ws x)) = algebraMap L Taux.field (Ps.iso x)
      rw [hsq]
      exact e.commutes (Ps.iso x)
    · by_cases hT : Taux.field ≤ B'.field
      · left
        let jB : B'.field →ₐ[L] Ω :=
          (IsScalarTower.toAlgHom L (galoisClosure S.base B).field Ω).comp
            (IntermediateField.inclusion (hB'.trans (le_galoisClosure S.base B)))
        let iB : M →ₐ[L] Ω := jB.comp ((IntermediateField.inclusion hT).comp e.toAlgHom)
        let iM := IsScalarTower.toAlgHom L M Ω
        have : IsGalois L iM.fieldRange := IsGalois.of_algEquiv iM.equivFieldRange
        have hrange := AlgHom.fieldRange_of_normal (iB.comp iM.equivFieldRange.symm.toAlgHom)
        have hE : E ≤ jD.fieldRange := by
          intro x hx
          change x ∈ Set.range jD
          refine (hjD x).mpr ?_
          let y : E := ⟨x, hx⟩
          have hy : iM (jE y) ∈ (iB.comp iM.equivFieldRange.symm.toAlgHom).fieldRange := by
            rw [hrange]
            exact AlgHom.mem_fieldRange.mpr ⟨_, rfl⟩
          obtain ⟨z, hz⟩ := AlgHom.mem_fieldRange.mp hy
          refine ⟨IntermediateField.inclusion hT (e (iM.equivFieldRange.symm z)), ?_⟩
          exact hz.trans (algebraMap_topEmbedding p Ω N L M y)
        exact ⟨jD.equivFieldRange.symm.toAlgHom.comp (IntermediateField.inclusion hE)⟩
      · exact Or.inr hT
  · exact hasCommonBaseConfigurations_cmModelField Ω S.top T w κ
      (fun a => (mem_densePrime jE hdE a).trans (by rw [hjE]; rfl))
      (fun x => (hκE x).trans (hjE x))

end Langlands.Global
