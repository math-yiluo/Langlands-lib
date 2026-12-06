import Langlands.Automorphic.LocalArithmeticTransport
import Langlands.Automorphic.Unramified.CyclicWeakInductionPairGammaOrder
import Langlands.BaseChange.CyclicInductionDiscreteSeriesPairLFactorStatement
import Langlands.BaseChange.CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement
import Langlands.BaseChange.CyclicInductionGenericUnitaryLiftHelpers
import Langlands.BaseChange.PseudoCoefficientExistenceReduction
import Langlands.BaseChange.TemperedCuspidalPairEulerFromGammaOrder
import Langlands.BaseChange.TwistedCharacter.SigmaIntertwinerTwist
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor
import Langlands.Representation.RankinSelberg.FieldTransport.LocalFieldEpsilon
import Langlands.TraceFormula.CyclicFieldGlobalizationProof

/-! # The pair L-identity from cuspidal globalization and temperedness -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

universe u v uV uW uV' uW'

namespace Langlands.BaseChange

open Automorphic Automorphic.CuspidalOperatorRealization Automorphic.Unramified
open GeneralLinear Global Global.AdelicFunctoriality Global.CompletionPadic
open Global.CuspidalPairFunctionalEquation Global.CuspidalPairFunctionalEquation.AutomorphicTwistSetup
open JacquetLanglands HarmonicAnalysis IsDedekindDomain _root_.Polynomial
open scoped NumberField FiniteExtension TensorProduct PadicField.CanonicalLocalField

attribute [local instance] rationalAddCommGroup continuousAddCommGroup smoothAddCommGroup
  formsAddCommGroup localAddCommGroup

private theorem localOrbitEquiv {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [IsGalois K L] [CompactSpace (AdeleQuotient L)]
    {p : FinitePlace K} (q : FinitePlacesAbove L p) (hq : ∀ w : FinitePlacesAbove L p, w = q)
    {r : ℕ} {S T : CuspidalOperatorRealization L r}
    (P : CuspidalSpectralPresentation.{0, 0} S) (Q : CuspidalSpectralPresentation.{0, 0} T)
    (hP : HasIrreducibleAdmissibleComponents P) (hQ : HasIrreducibleAdmissibleComponents Q)
    (θ : E ≃+* q.1.adicCompletion L) (σ₀ : E ≃ₐ[F] E) (σK : L ≃ₐ[K] L) (k : ℕ)
    (hConj : S.isoClass.IsGaloisConjugate ((σK⁻¹) ^ k) T.isoClass)
    (hθ : letI : q.1.asIdeal.LiesOver p.asIdeal := q.2
      ∀ x : E, θ ((σ₀ ^ k) x) = ((uniquePlaceCompletionAutEquiv q hq σK) ^ k) (θ x))
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear (r + 1) E) W)
    (eτ : Representation.Equiv
      ((P.localComponent q.1).representation.comp (rankFieldMap rfl θ)) τ) :
    Nonempty (Representation.Equiv ((Q.localComponent q.1).representation.comp (rankFieldMap rfl θ))
      (τ.comp (entrywiseAut (σ₀ ^ k) (r + 1)).toMonoidHom)) := by
  let : q.1.asIdeal.LiesOver p.asIdeal := q.2
  let σq := uniquePlaceCompletionAutEquiv q hq σK
  let fθ := rankFieldMap (a := r + 1) rfl θ
  obtain ⟨e⟩ := CuspidalSpectralPresentation.nonempty_localComponent_equiv_of_galoisConjugate
    (F := K) (E := L) (r := r) (T := S) (U := T) q P Q hq
    ((σK⁻¹) ^ k) hConj (hP q.1).1 (hQ q.1).1
  have hinv : (uniquePlaceCompletionAutEquiv q hq ((σK⁻¹) ^ k))⁻¹ = σq ^ k := by
    simp [σq, inv_pow]
  rw [hinv] at e
  refine ⟨(e.compHom fθ).symm.trans ?_⟩
  have hmap : (entrywiseAut (σq ^ k) (r + 1)).toMonoidHom.comp fθ =
      fθ.comp (entrywiseAut (σ₀ ^ k) (r + 1)).toMonoidHom := by
    apply MonoidHom.ext
    intro g
    apply Matrix.GeneralLinearGroup.ext
    intro a j
    exact (hθ (g.1 a j)).symm
  change Representation.Equiv ((P.localComponent q.1).representation.comp
    ((entrywiseAut (σq ^ k) (r + 1)).toMonoidHom.comp fθ)) _
  rw [hmap]
  exact eτ.compHom (entrywiseAut (σ₀ ^ k) (r + 1)).toMonoidHom

private theorem existsCuspidalOrbit {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [IsGalois K L] [CompactSpace (AdeleQuotient L)]
    {p : FinitePlace K} (q : FinitePlacesAbove L p) (hq : ∀ w : FinitePlacesAbove L p, w = q)
    {r : ℕ} (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{0, 0} T)
    (hP : HasIrreducibleAdmissibleComponents P)
    (θ : E ≃+* q.1.adicCompletion L) (σ₀ : E ≃ₐ[F] E) (σK : L ≃ₐ[K] L)
    (hθ : letI : q.1.asIdeal.LiesOver p.asIdeal := q.2
      ∀ x : E, θ (σ₀ x) = uniquePlaceCompletionAutEquiv q hq σK (θ x))
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear (r + 1) E) W)
    (eτ : Representation.Equiv
      ((P.localComponent q.1).representation.comp (rankFieldMap rfl θ)) τ) :
    ∃ (U : Fin (Module.finrank K L) → CuspidalOperatorRealization L r)
      (R : ∀ i, CuspidalSpectralPresentation.{0, 0} (U i)),
      (∀ i, HasIrreducibleAdmissibleComponents (R i)) ∧
      (∀ i : Fin (Module.finrank K L),
        T.isoClass.IsGaloisConjugate ((σK⁻¹) ^ (i : ℕ)) (U i).isoClass) ∧
      ∀ i, Nonempty (Representation.Equiv
        (((R i).localComponent q.1).representation.comp (rankFieldMap rfl θ))
        (τ.comp (entrywiseAut (σ₀ ^ (i : ℕ)) (r + 1)).toMonoidHom)) := by
  let : q.1.asIdeal.LiesOver p.asIdeal := q.2
  let σq := uniquePlaceCompletionAutEquiv q hq σK
  have hθpow (k : ℕ) (x : E) : θ ((σ₀ ^ k) x) = (σq ^ k) (θ x) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, hθ, ih]
  have hExistsU (i : Fin (Module.finrank K L)) : ∃ U : CuspidalOperatorRealization L r,
      T.isoClass.IsGaloisConjugate ((σK⁻¹) ^ (i : ℕ)) U.isoClass :=
    ⟨T.arithmeticComap (((σK⁻¹) ^ (i : ℕ)).toRingEquiv.symm),
      IsoClass.isGaloisConjugate_galoisConj _ _⟩
  obtain ⟨U, hConj⟩ := Classical.axiomOfChoice hExistsU
  have hExistsR (i : Fin (Module.finrank K L)) : ∃ R : CuspidalSpectralPresentation.{0, 0} (U i),
      HasIrreducibleAdmissibleComponents R :=
    exists_irreducibleCuspidalPresentation r (U i)
  obtain ⟨R, hR⟩ := Classical.axiomOfChoice hExistsR
  refine ⟨U, R, hR, hConj, fun i => ?_⟩
  exact localOrbitEquiv (K := K) (L := L) (r := r) q hq P (R i) hP (hR i) θ σ₀ σK i
    (hConj i) (hθpow i) τ eτ

/-- The pair L-identity follows from realization of each prescribed κ-lift by
cuspidal weak induction and temperedness of each lift. -/
def CyclicInductionDiscreteSeriesPairLFactorReductionStatement : Prop :=
  CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement.{u, v, uV, uW} →
  CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement.{u, v, uV', uW'} →
  CyclicInductionDiscreteSeriesTemperedStatement.{u, v, uV, uW} →
  CyclicInductionDiscreteSeriesTemperedStatement.{u, v, uV', uW'} →
  CyclicInductionDiscreteSeriesPairLFactorStatement.{u, v, uV, uW, uV', uW'}

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 360000 in
set_option linter.style.haveILetI false in
theorem cyclicInductionDiscreteSeriesPairLFactor_of_inputs :
    CyclicInductionDiscreteSeriesPairLFactorReductionStatement.{u, v, uV, uW, uV', uW'} := by
  classical
  intro hGlob hGlob' hTemp hTemp' F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m m' hcyc hm hm'
    κ hκ hker b e₀ e₀' he₀ he₀' hsign hsign'
    W _ _ τ W' _ _ τ' V _ _ π hπ B c V' _ _ π' hπ' B' c'
    hτirr hτ hτ'irr hτ' hπirr hπ'irr hlift hlift'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm'.ne'
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.mul_pos hm hcyc.pos).ne'
  obtain ⟨n', hn'⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.mul_pos hm' hcyc.pos).ne'
  have hπtemp := hTemp F E σ₀ d (r + 1) hcyc hm κ hκ hker b e₀ he₀ hsign
    W τ V π hπ B c hτirr hτ hπirr hlift
  have hπ'temp := hTemp' F E σ₀ d (r' + 1) hcyc hm' κ hκ hker b e₀' he₀' hsign'
    W' τ' V' π' hπ' B' c' hτ'irr hτ' hπ'irr hlift'
  obtain ⟨K, L, iK, iL, iNK, iNL, iKL, σK, hcycK, hinf,
    ⟨p, φ, ψ, hφ, hφi, hbase, hgen, hψ⟩, hsplit, hinert⟩ :=
    TraceFormula.cyclicFieldGlobalization F E σ₀ d hcyc (Field.toIsField E)
  -- Inline the structures that occur in the types of the completion identifications.
  letI : Field K := iK
  letI : Field L := iL
  letI : NumberField K := iNK
  letI : NumberField L := iNL
  letI : Algebra K L := iKL
  let : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  let : CompactSpace (AdeleQuotient L) := compactSpace_adeleQuotient L
  let : IsGalois K L := (IsCyclicAlgebra.isGalois_and_zpowers hcycK).1
  have hdegree : Module.finrank K L = d := hcycK.2.1
  let q := placeAbove (L := L) p
  let : q.1.asIdeal.LiesOver p.asIdeal := q.2
  have hq (w : FinitePlacesAbove L p) : w = q :=
    (subsingleton_finitePlacesAbove_of_tensorField p ψ).elim w q
  obtain ⟨S, T, P, Q, hP, hQ, hWeak, ⟨eπ⟩, ⟨eτ⟩⟩ :=
    hGlob F E σ₀ d r n hcyc hn K L σK hcycK hinf p φ ψ hφ hφi hbase hgen hψ
      hsplit hinert q hq κ hκ hker b e₀ he₀ hsign W τ V π hπ B c hτirr hτ hπirr hlift
  obtain ⟨S', T', P', Q', hP', hQ', hWeak', ⟨eπ'⟩, ⟨eτ'⟩⟩ :=
    hGlob' F E σ₀ d r' n' hcyc hn' K L σK hcycK hinf p φ ψ hφ hφi hbase hgen hψ
      hsplit hinert q hq κ hκ hker b e₀' he₀' hsign' W' τ' V' π' hπ' B' c'
      hτ'irr hτ' hπ'irr hlift'
  let θ := ψ.symm.trans (tensorUniqueCompletion p q hq).toRingEquiv
  with_reducible
    change (Representation.Equiv ((Q.localComponent q.1).representation.comp
      (rankFieldMap (a := r + 1) (b := r + 1) rfl θ)) τ) at eτ
    change (Representation.Equiv ((Q'.localComponent q.1).representation.comp
      (rankFieldMap (a := r' + 1) (b := r' + 1) rfl θ)) τ') at eτ'
  have hθ : Continuous θ ∧ Continuous θ.symm := by
    let : TopologicalSpace (p.adicCompletion K ⊗[K] L) :=
      moduleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
    have hcomp := tensorUniqueCompletion_bicontinuous p q hq
    exact ⟨hcomp.1.comp hψ.2, hψ.1.comp hcomp.2⟩
  have hF : @Continuous F (padicField p).Carrier _ (padicField p).canonicalTopologicalData.topology
      φ.symm := by
    rw [← completion_topology_eq p]
    exact hφi
  have hFi : @Continuous (padicField p).Carrier F (padicField p).canonicalTopologicalData.topology _
      φ := by
    rw [← completion_topology_eq p]
    exact hφ
  have hE : @Continuous E (padicField q.1).Carrier _ (padicField q.1).canonicalTopologicalData.topology
      θ := by
    rw [← completion_topology_eq q.1]
    exact hθ.1
  have hEi : @Continuous (padicField q.1).Carrier E (padicField q.1).canonicalTopologicalData.topology _
      θ.symm := by
    rw [← completion_topology_eq q.1]
    exact hθ.2
  let σq := uniquePlaceCompletionAutEquiv q hq σK
  have hθgen (x : E) : θ (σ₀ x) = σq (θ x) := by
    have hx := hgen (ψ.symm x)
    rw [RingEquiv.apply_symm_apply] at hx
    rw [← hx]
    change tensorUniqueCompletion p q hq
        (ψ.symm (ψ (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[K] _)
          σK (ψ.symm x)))) = _
    rw [RingEquiv.symm_apply_apply]
    exact tensorUniqueCompletion_congr p q hq σK (ψ.symm x)
  let I := Fin (Module.finrank K L)
  with_reducible
    have hOrbitData :=
      existsCuspidalOrbit (F := F) (E := E) (K := K) (L := L) (p := p) (r := r') q hq
        T' Q' hQ' θ σ₀ σK hθgen τ' eτ'
  obtain ⟨U, R, hR, hConj, hOrbit⟩ := hOrbitData
  let eOrbit (i : I) := Classical.choice (hOrbit i)
  let D := standardCuspidalPairSetupOfPresentations P P' hP hP'
  let C (i : I) := standardCuspidalPairSetupOfPresentations Q (R i) hQ (hR i)
  have hgenInv (g : L ≃ₐ[K] L) : g ∈ Subgroup.zpowers σK⁻¹ := by
    rw [Subgroup.zpowers_inv]
    exact (IsCyclicAlgebra.isGalois_and_zpowers hcycK).2 g
  have hsingle : (Finset.univ : Finset (FinitePlacesAbove L p)) = {q} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun w _ => hq w⟩
  have hOrders (z : ℂ) : meromorphicOrderAt (D.localFactors 1 (.inr p)).gamma z =
      ∑ i : I, meromorphicOrderAt ((C i).localFactors 1 (.inr q.1)).gamma z := by
    simpa only [hsingle, Finset.sum_singleton] using
      cyclicWeakInductionPairGammaOrder.{0, 0, 0, 0} K L σK⁻¹ hgenInv
        S S' T T' U P P' Q R hP hP' hQ hR hConj hWeak hWeak' p z
  have htP := isTempered_of_rankFieldMap (padicField p) φ.symm hF hFi hn
    (P.localComponent p).representation ((isTemperedRep_iff_of_equiv eπ).mpr hπtemp)
  have htP' := isTempered_of_rankFieldMap (padicField p) φ.symm hF hFi hn'
    (P'.localComponent p).representation ((isTemperedRep_iff_of_equiv eπ').mpr hπ'temp)
  have hDtemp : D.IsTemperedAt p := by
    dsimp only [IsTemperedAt, D, standardCuspidalPairSetupOfPresentations,
      standardCuspidalPairTwistSetup]
    exact ⟨htP, htP'⟩
  have hCtemp (i : I) : (C i).IsTemperedAt q.1 := by
    have horbit := (isTemperedRep_of_isSquareIntegrable hτ').comp_continuousMulEquiv
      (entrywiseAutContinuous (σ₀ ^ (i : ℕ)) (r' + 1))
    have htQ := isTempered_of_rankFieldMap (padicField q.1) θ hE hEi rfl
      (Q.localComponent q.1).representation
      ((isTemperedRep_iff_of_equiv eτ).mpr (isTemperedRep_of_isSquareIntegrable hτ))
    have htR := isTempered_of_rankFieldMap (padicField q.1) θ hE hEi rfl
      ((R i).localComponent q.1).representation ((isTemperedRep_iff_of_equiv (eOrbit i)).mpr horbit)
    dsimp only [IsTemperedAt, C, standardCuspidalPairSetupOfPresentations,
      standardCuspidalPairTwistSetup]
    with_reducible exact ⟨htQ, htR⟩
  have hEuler := temperedCuspidalPairEulerFromGammaOrder.{0, 0, 0, 0, 0}
    K L D C p q hDtemp hCtemp hOrders
  let f := q.1.asIdeal.inertiaDeg (𝓞 K)
  have hresF := LocalFieldData.residueCardinality_of_continuous_ringEquiv
    (LocalFieldData.ofInstances F) (padicField p).canonicalTopologicalData.toLocalFieldData
    φ.symm hF hFi
  have hresE := LocalFieldData.residueCardinality_of_continuous_ringEquiv
    (LocalFieldData.ofInstances E) (padicField q.1).canonicalTopologicalData.toLocalFieldData
    θ hE hEi
  have hres : (LocalFieldData.ofInstances E).residueCardinality =
      (LocalFieldData.ofInstances F).residueCardinality ^ f := by
    rw [← hresF, ← hresE]
    change (padicField q.1).canonicalTopologicalData.residueCardinality =
      (padicField p).canonicalTopologicalData.residueCardinality ^ f
    rw [canonicalResidueCardinality_eq_absNorm q.1, canonicalResidueCardinality_eq_absNorm p]
    exact (Ideal.absNorm_pow_inertiaDeg p.asIdeal q.1.asIdeal).symm
  have hLower := padicPairEulerFieldPullback F (padicField p) φ.symm hF hFi hn hn'
    (D.P.localComponent p).representation (D.P'.localComponent p).representation
    (D.additive p) (D.measure p) (D.finiteData 1 p).1 (D.finiteData_one_lPolynomial_specs p).1
  have hUpper (i : I) := padicPairEulerFieldPullback E (padicField q.1) θ hE hEi rfl rfl
    ((C i).P.localComponent q.1).representation ((C i).P'.localComponent q.1).representation
    ((C i).additive q.1) ((C i).measure q.1) ((C i).finiteData 1 q.1).1
    ((C i).finiteData_one_lPolynomial_specs q.1).1
  let Qpoly (k : ℕ) : ℂ[X] := if hk : k < Module.finrank K L then
    ((C ⟨k, hk⟩).finiteData 1 q.1).1 else 1
  have hQpoly (i : I) : Qpoly i = ((C i).finiteData 1 q.1).1 := dite_eq_left i.2
  let i₀ : I := ⟨0, hdegree ▸ hcyc.pos⟩
  refine ⟨completionAdditivePullback (padicField p) φ.symm hF (D.additive p),
    completionHaarPullback (padicField p) φ.symm hF hFi (D.measure p),
    completionAdditivePullback (padicField q.1) θ hE ((C i₀).additive q.1),
    completionHaarPullback (padicField q.1) θ hE hEi ((C i₀).measure q.1),
    f, (D.finiteData 1 p).1, Qpoly, hres, ?_, ?_, ?_⟩
  · with_reducible
      exact (AllField.RankinSelberg.IsPadicRankLPolynomial.congr_equiv eπ eπ').mp hLower
  · intro k hk
    let i : I := ⟨k, hdegree ▸ hk⟩
    change AllField.RankinSelberg.IsPadicRankLPolynomial _ _ τ
      (τ'.comp (entrywiseAut (σ₀ ^ (i : ℕ)) (r' + 1)).toMonoidHom) (Qpoly i)
    rw [hQpoly i]
    with_reducible
      exact (AllField.RankinSelberg.IsPadicRankLPolynomial.congr_equiv eτ (eOrbit i)).mp (hUpper i)
  · calc
      (D.finiteData 1 p).1 = ∏ i : I, (Qpoly i).comp (X ^ f) := by
        simpa only [hQpoly] using hEuler
      _ = ∏ k ∈ Finset.range d, (Qpoly k).comp (X ^ f) := by
        rw [← hdegree]
        exact Fin.prod_univ_eq_prod_range (fun k => (Qpoly k).comp (X ^ f)) (Module.finrank K L)

end Langlands.BaseChange
