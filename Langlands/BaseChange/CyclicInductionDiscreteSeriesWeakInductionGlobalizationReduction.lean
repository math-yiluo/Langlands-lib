import Langlands.Automorphic.LocalArithmeticTransport
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.Automorphic.Unramified.InducedEulerCuspidalFiberProof
import Langlands.Automorphic.Unramified.WeakInductionUniqueness
import Langlands.BaseChange.CyclicInductionDiscreteSeriesFibreTraceIdentityStatement
import Langlands.BaseChange.CyclicInductionDiscreteSeriesGlobalComparisonReduction
import Langlands.BaseChange.CyclicInductionDiscreteSeriesTraceNonvanishing
import Langlands.BaseChange.CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement
import Langlands.BaseChange.CyclicInductionGaloisTraceInvariance
import Langlands.BaseChange.CyclicInductionKappaLiftUniqueProof
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Clifford.CoinductionDescent
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-!
# Cuspidal weak-induction globalization of a discrete-series `κ`-lift from the fibre trace identity

This module proves that `CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement`
(Henniart–Herb 1995, the global realization used in §8.14) follows from
`CyclicInductionDiscreteSeriesFibreTraceIdentityStatement` (§§8.2–8.10 restricted to one Hecke
fibre). The other inputs are proved theorems of the Library: the Galois conjugacy of cuspidal
classes with equal induced Euler polynomials (Lemmas 8.11 and 8.13), the invariance of traces
under Galois conjugation on matching tests (§4.4, Remark 2), the local nonvanishing of §8.12,
the regular transfer (Theorem 3.8), the uniqueness of weak automorphic induction and the
uniqueness of `κ`-lifts (§3.11, Corollary). See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open MeasureTheory
open scoped NNReal

universe u v uV uW

namespace Langlands.BaseChange

open Automorphic Automorphic.CuspidalOperatorRealization Automorphic.Unramified
open GeneralLinear Global Global.AdelicFunctoriality
open Global.CuspidalPairFunctionalEquation
open JacquetLanglands HarmonicAnalysis IsDedekindDomain
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped NumberField FiniteExtension TensorProduct

attribute [local instance] rationalAddCommGroup continuousAddCommGroup smoothAddCommGroup
  formsAddCommGroup localAddCommGroup

/-- The entrywise field map between equal ranks is the entrywise map after relabelling the rows
and columns along the equality of ranks. -/
private theorem rankFieldMap_eq_map_comp_reindex {F : Type u} {E : Type v} [Field F] [Field E]
    {a b : ℕ} (h : a = b) (e : F ≃+* E) :
    rankFieldMap h e = (Matrix.GeneralLinearGroup.map e.toRingHom).comp
      (GeneralLinear.reindex (R := F) (finCongr h.symm)).symm.toMonoidHom := by
  subst h
  ext g i j
  simp [rankFieldMap, GeneralLinear.reindex]

/-- The entrywise field map between equal ranks is surjective. -/
private theorem rankFieldMap_surjective {F : Type u} {E : Type v} [Field F] [Field E]
    {a b : ℕ} (h : a = b) (e : F ≃+* E) : Function.Surjective (rankFieldMap h e) := by
  subst h
  intro g
  refine ⟨Matrix.GeneralLinearGroup.map e.symm.toRingHom g, ?_⟩
  ext i j
  simp [rankFieldMap]

/-- Precomposition of an equivalence of representations with a group homomorphism. -/
private def equivCompHom {G : Type*} {H : Type*} [Group G] [Group H]
    {V₁ : Type*} {V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} (f : H →* G)
    (e : ρ₁.Equiv ρ₂) : Representation.Equiv (ρ₁.comp f) (ρ₂.comp f) :=
  Representation.Equiv.mk e.toLinearEquiv fun h => e.isIntertwining' (f h)

/-- The component at the unique place `q` above `p` of a Galois conjugate of a cuspidal
representation by `(σK⁻¹)^k` is the conjugate of the component by `σ₀^k`, when the local field
isomorphism intertwines `σ₀` with the completion of `σK`. -/
private theorem localOrbitEquivOfConjugate {F : Type u} {E : Type v} [Field F] [Field E]
    [Algebra F E]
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
  refine ⟨(equivCompHom fθ e).symm.trans ?_⟩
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
  exact equivCompHom (entrywiseAut (σ₀ ^ k) (r + 1)).toMonoidHom eτ

/-- The cuspidal weak-induction globalization of discrete-series `κ`-lifts follows from the trace
identity on the Hecke fibre of a globalized discrete series, at the universes `u` of the base
field, `v` of the extension field, `uV` of the space of `π` and `uW` of the space of `τ`. -/
def CyclicInductionDiscreteSeriesWeakInductionGlobalizationReductionStatement : Prop :=
  CyclicInductionDiscreteSeriesFibreTraceIdentityStatement.{u, v, uW} →
    CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement.{u, v, uV, uW}

set_option linter.style.haveILetI false in
/-- Henniart–Herb §§8.11–8.14: the cuspidal representations on the `GL_{r+1}` side of the fibre
trace identity are the Galois conjugates of `T`, so its left side is a nonzero multiple of the
trace of `τ`; the right side has at most one term by the uniqueness of weak induction, and
exactly one by the local nonvanishing and the regular transfer; rescaling the Haar measures makes
the component at `p` of that term a `κ`-lift of `τ`, hence isomorphic to `π`. -/
theorem cyclicInductionDiscreteSeriesWeakInductionGlobalization_of_fibreTraceIdentity :
    CyclicInductionDiscreteSeriesWeakInductionGlobalizationReductionStatement.{u, v, uV, uW} := by
  classical
  intro hfib F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d r n hcyc hn K L _ _ _ _ _ _ _ σK hcycK hinf
    p φ ψ hφ hφi hbase hgen hψ _hsplit hinert q hq κ hκ hker b e₀ he₀ hsign
    W _ _ τ V _ _ π hπ A c hτirr hτ hπirr hlift
  have := LocalFieldTopology.generalLinear_t2Space F ((r + 1) * d)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F ((r + 1) * d)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F ((r + 1) * d)
  have := LocalFieldTopology.generalLinear_t2Space E (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (r + 1)
  have := LocalFieldTopology.generalLinear_secondCountableTopology F ((r + 1) * d)
  have := LocalFieldTopology.generalLinear_secondCountableTopology E (r + 1)
  let : MeasurableSpace (GeneralLinear ((r + 1) * d) F) := borel _
  have : BorelSpace (GeneralLinear ((r + 1) * d) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
  have : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
  let : IsGalois K L := (IsCyclicAlgebra.isGalois_and_zpowers hcycK).1
  let : FiniteDimensional K L := hcycK.1
  let : q.1.asIdeal.LiesOver p.asIdeal := q.2
  let θ := ψ.symm.trans (tensorUniqueCompletion p q hq).toRingEquiv
  obtain ⟨μG, hμG, μH, hμH, T, P, hP, ⟨eτ⟩, I, ρ, Q, hQ, a, a₀, hinj, hQirr, hEuler, hall,
    ha, ha₀, J, Ξ, D, hD, B, cB, hJinj, hJ, htrace⟩ :=
    hfib F E σ₀ d r hcyc K L σK hcycK hinf p φ ψ hφ hφi hbase hgen hψ hinert κ hκ hker b e₀ he₀
      hsign W τ hτirr hτ n hn.symm q hq
  have eτ' : Representation.Equiv
      ((P.localComponent q.1).representation.comp (rankFieldMap rfl θ)) τ := eτ
  -- The completion of `σK` at `q` corresponds to `σ₀` under `θ`.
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
  have hθpow (k : ℕ) (x : E) : θ ((σ₀ ^ k) x) = (σq ^ k) (θ x) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, hθgen, ih]
  -- Every element of `Gal(L/K)` is a natural power of `σK⁻¹`.
  have hpow (g : L ≃ₐ[K] L) : ∃ k : ℕ, (σK⁻¹) ^ k = g := by
    have hg : g ∈ Subgroup.zpowers σK⁻¹ := by
      rw [Subgroup.zpowers_inv]
      exact (IsCyclicAlgebra.isGalois_and_zpowers hcycK).2 g
    exact (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hg)
  -- Each `ρ i` is a Galois conjugate of `T`; the indexing set is finite.
  have hconj (i : I) : ∃ g : L ≃ₐ[K] L, T.isoClass.IsGaloisConjugate g (ρ i).isoClass :=
    inducedEulerCuspidalFiber.{0, 0, 0} K L T (ρ i) P (Q i) (hEuler i)
  choose g hg using hconj
  have hIfin : Finite I := by
    refine Finite.of_injective g fun i i' h => hinj ?_
    have hi' : T.isoClass.IsGaloisConjugate (g i) (ρ i').isoClass := by
      rw [h]
      exact hg i'
    exact IsoClass.IsArithmeticTransport.target_unique (hg i) hi'
  let : Fintype I := Fintype.ofFinite I
  -- On matching tests, the trace of each `ρ i` at `q` is the trace of `τ`.
  have htr (φ' : GeneralLinear ((r + 1) * d) F → ℂ) (f : SchwartzBruhat (GeneralLinear (r + 1) E))
      (hfreg : ∀ h : GeneralLinear (r + 1) E, f h ≠ 0 →
        IsRegularSemisimple (restrictionEmbedding b (r + 1) h))
      (hmatch : AreKappaMatching b κ σ₀ e₀ μG μH φ' f) (i : I) :
      Character.distribution μH (presentationComponentVia (Q i) q.1 θ) (hQ i) f =
        Character.distribution μH τ hτ.isAdmissible f := by
    obtain ⟨k, hk⟩ := hpow (g i)
    have hConj : T.isoClass.IsGaloisConjugate ((σK⁻¹) ^ k) (ρ i).isoClass := by
      rw [hk]
      exact hg i
    obtain ⟨e⟩ := localOrbitEquivOfConjugate q hq P (Q i) hP (hQirr i) θ σ₀ σK k hConj
      (hθpow k) τ eτ'
    have e' : (presentationComponentVia (Q i) q.1 θ).Equiv
        (τ.comp (Matrix.GeneralLinearGroup.map ((σ₀ ^ k : E ≃ₐ[F] E) : E →+* E))) := e
    have hτk := (isAdmissible_iff_of_equiv e').mp (hQ i)
    rw [Character.distribution_eq_of_equiv μH (hQ i) hτk e']
    exact cyclicInductionGaloisTraceInvariance.{u, v, uW} F E σ₀ d (r + 1) hcyc (Nat.succ_pos r)
      κ hκ hker b e₀ he₀ hsign W τ hτirr hτ.isAdmissible μG μH φ' f hfreg hmatch k hτk
  -- Hence the left side of the trace identity is `|I| · a₀ · tr τ(f)`.
  have hLsum (φ' : GeneralLinear ((r + 1) * d) F → ℂ) (f : SchwartzBruhat (GeneralLinear (r + 1) E))
      (hfreg : ∀ h : GeneralLinear (r + 1) E, f h ≠ 0 →
        IsRegularSemisimple (restrictionEmbedding b (r + 1) h))
      (hmatch : AreKappaMatching b κ σ₀ e₀ μG μH φ' f) (s : ℂ)
      (hs : HasSum (fun i => a i * Character.distribution μH
        (presentationComponentVia (Q i) q.1 θ) (hQ i) f) s) :
      s = (Fintype.card I : ℂ) * (a₀ * Character.distribution μH τ hτ.isAdmissible f) := by
    rw [hs.unique (hasSum_fintype _)]
    rw [Finset.sum_congr rfl fun i _ => by rw [htr φ' f hfreg hmatch i, ha i (g i) (hg i)]]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card I : ℂ) ≠ 0 := by
    obtain ⟨i₁, _⟩ := hall 1
    have hpos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i₁⟩
    exact_mod_cast hpos.ne'
  -- The weak inductions `Ξ j` of `T` are all isomorphic, so `J` has at most one element.
  have hweak (j : J) : (Ξ j).isoClass.IsWeakInductionOf.{0, 0, 0, 0} T.isoClass :=
    (IsoClass.isWeakInductionOf_isoClass_iff (Ξ j) T).mpr ⟨D j, P, (hJ j).2.2.1⟩
  have hJsub (j j' : J) : j = j' :=
    hJinj (weakInductionUniqueness_of_cuspidalEulerConstituentRecovery.{0, 0, 0, 0}
      cuspidalSpectralRigidity.{0, 0}.2.2 K L n r _ _ _ (hweak j) (hweak j'))
  -- A matching pair on which the trace of `τ` does not vanish.
  obtain ⟨f₀, hf₀reg, hf₀comp, hf₀ne⟩ :=
    cyclicInductionDiscreteSeriesTraceNonvanishing.{u, v, uW} F E σ₀ d (r + 1) hcyc
      (Nat.succ_pos r) κ hκ hker b e₀ he₀ hsign W τ hτirr hτ μH
  obtain ⟨φ₀, hφ₀reg, hmatch₀⟩ :=
    (cyclicInductionRegularTransfer.{u, v} F E σ₀ d (r + 1) hcyc κ hker b e₀ he₀ hsign
      μG μH).2 f₀ hf₀reg hf₀comp
  obtain ⟨s₀, hL₀, hR₀⟩ := htrace φ₀ f₀ hφ₀reg hf₀reg hmatch₀
  have hs₀ne : s₀ ≠ 0 := by
    rw [hLsum φ₀ f₀ hf₀reg hmatch₀ s₀ hL₀]
    exact mul_ne_zero hcard (mul_ne_zero ha₀ hf₀ne)
  -- The right side is not empty.
  obtain ⟨j₀⟩ : Nonempty J := by
    by_contra hJ0
    rw [not_nonempty_iff] at hJ0
    exact hs₀ne (hR₀.unique hasSum_empty)
  let π' := presentationComponentReindexed (D j₀) p φ hn.symm
  have hid (φ' : SchwartzBruhat (GeneralLinear ((r + 1) * d) F))
      (f : SchwartzBruhat (GeneralLinear (r + 1) E)) (hφreg : IsRegularSupported φ')
      (hfreg : ∀ h : GeneralLinear (r + 1) E, f h ≠ 0 →
        IsRegularSemisimple (restrictionEmbedding b (r + 1) h))
      (hmatch : AreKappaMatching b κ σ₀ e₀ μG μH φ' f) :
      cB j₀ * twistedDistribution μG π' (hD j₀) (B j₀) φ' =
        (Fintype.card I : ℂ) * (a₀ * Character.distribution μH τ hτ.isAdmissible f) := by
    obtain ⟨s, hL, hR⟩ := htrace φ' f hφreg hfreg hmatch
    rw [← hLsum φ' f hfreg hmatch s hL]
    exact (hR.unique (hasSum_single j₀ fun j hj => absurd (hJsub j j₀) hj)).symm
  have hc₀ : cB j₀ ≠ 0 := by
    intro h0
    have h := hid φ₀ f₀ hφ₀reg hf₀reg hmatch₀
    rw [h0, zero_mul, ← hLsum φ₀ f₀ hf₀reg hmatch₀ s₀ hL₀] at h
    exact hs₀ne h.symm
  -- Rescaling the Haar measures: the component of `Ξ j₀` at `p` is a `κ`-lift of `τ`.
  let C : ℂ := (Fintype.card I : ℂ) * a₀ / cB j₀
  have hlift' : IsKappaLift b κ σ₀ e₀ τ hτ.isAdmissible π' (hD j₀) (B j₀) C := by
    refine ⟨div_ne_zero (mul_ne_zero hcard ha₀) hc₀, (hJ j₀).2.2.2, ?_⟩
    intro μG' _ μH' _ φ' f hφreg hfreg hmatch
    obtain ⟨s, hs, rfl⟩ := exists_eq_smul_of_isHaarMeasure μG' μG
    obtain ⟨t, ht, rfl⟩ := exists_eq_smul_of_isHaarMeasure μH' μH
    have hmatch₀ := areKappaMatching_of_smul_measures hs ht hmatch
    have hfreg₀ : ∀ h : GeneralLinear (r + 1) E, ((t : ℂ) • f) h ≠ 0 →
        IsRegularSemisimple (restrictionEmbedding b (r + 1) h) :=
      fun h hh => hfreg h (right_ne_zero_of_mul hh)
    have hφreg₀ : IsRegularSupported (((s : ℂ) • φ' : SchwartzBruhat _) :
        GeneralLinear ((r + 1) * d) F → ℂ) :=
      fun x hx => hφreg x (right_ne_zero_of_mul hx)
    have h := hid ((s : ℂ) • φ') ((t : ℂ) • f) hφreg₀ hfreg₀ hmatch₀
    simp only [map_smul, smul_eq_mul] at h
    rw [distribution_smul_measure, twistedDistribution_smul_measure]
    simp only [C]
    field_simp
    linear_combination h
  -- Uniqueness of `κ`-lifts identifies that component with `π`.
  have hπ'irr : π'.IsIrreducible := by
    have hsurj := rankFieldMap_surjective hn φ.symm
    rw [rankFieldMap_eq_map_comp_reindex hn] at hsurj
    exact (Clifford.isIrreducible_comp_iff_of_surjective _ hsurj
      ((D j₀).localComponent p).representation).mpr ((hJ j₀).2.1 p).1
  obtain ⟨eπ⟩ := cyclicInductionKappaLiftUnique F E σ₀ d (r + 1) hcyc (Nat.succ_pos r) κ hκ hker
    b e₀ he₀ hsign W τ hτ.isAdmissible _ π' (hD j₀) (B j₀) C V π hπ A c hτirr hπ'irr hπirr
    hlift' hlift
  refine ⟨Ξ j₀, T, D j₀, P, (hJ j₀).2.1, hP, hweak j₀, ⟨?_⟩, ⟨eτ'⟩⟩
  rw [rankFieldMap_eq_map_comp_reindex hn φ.symm]
  exact eπ

end Langlands.BaseChange
