import Langlands.Endoscopy.GenericIntertwining.PinnedPairTransportStatement
import Langlands.Endoscopy.ECR.ConjugateOuter
import Langlands.HarmonicAnalysis.CharacterTransport
import Langlands.Representation.Classification.InverseTransposeAnalyticProof
import Langlands.Representation.Classification.RegularLanglandsDataUniquenessProof
import Langlands.Representation.NormalizedIntertwining.TemperedNormalizingFactors
import Langlands.Representation.RankinSelberg.AdjacentRankLargeTwistLDivisibility
import Langlands.Representation.RankinSelberg.FieldTransport.Padic
import Langlands.Representation.RankinSelberg.LanglandsPairLPolynomialReduction
import Langlands.Representation.Whittaker.PadicCharacterIndependence
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-! # The pinned twist and the Rankin–Selberg polynomial of a tempered pair -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open BaseChange GeneralLinear HarmonicAnalysis MeasureTheory NormalizedIntertwining
open RankinSelberg _root_.Polynomial

universe u v w z

namespace PinnedPair

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
  [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier)

/-- The same coefficient action over the p-adic ground field. -/
def padicAut (hcont : letI := F.canonicalTopologicalData.topology; Continuous c) :
    F.Carrier ≃ₐ[_root_.Padic p] F.Carrier := by
  letI := F.canonicalTopologicalData.topology
  haveI := F.canonicalTopologicalData.fieldT2
  haveI := F.canonicalTopologicalData.moduleTopology
  have ha := continuous_algebraMap (_root_.Padic p) F.Carrier
  refine { c.toRingEquiv with commutes' := fun a => ?_ }
  exact congrFun ((_root_.Padic.denseRange_ratCast p).equalizer (hcont.comp ha) ha
    (funext fun q => by simp only [Function.comp_apply, map_ratCast])) a

/-- A continuous field involution preserves each regular additive Haar measure. -/
theorem map_additiveHaar (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (μ : letI := F.canonicalTopologicalData.topology; letI := borel F.Carrier
      AdditiveHaarMeasure F.Carrier) :
    letI := F.canonicalTopologicalData.topology
    letI := borel F.Carrier
    μ.measure.map c = μ.measure := by
  let := F.canonicalTopologicalData.topology
  let := F.canonicalTopologicalData.valuativeRel
  let := F.canonicalTopologicalData.localField
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  have invol (x : F.Carrier) : c (c x) = x := congrArg (fun a => a x) hc
  let e : F.Carrier ≃ₜ+ F.Carrier :=
    { toFun := c, invFun := c, left_inv := invol, right_inv := invol
      map_add' := map_add c, continuous_toFun := hcont, continuous_invFun := hcont }
  have he : e.trans e = ContinuousAddEquiv.refl F.Carrier := by ext x; exact invol x
  have hmod : addEquivAddHaarChar e = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).mp
    rw [sq, ← addEquivAddHaarChar_trans, he, addEquivAddHaarChar_refl]
  have h := addEquivAddHaarChar_smul_map μ.measure e
  rw [hmod, one_smul] at h
  exact h

/-- Simultaneous entrywise pullback keeps the polynomial, with the original
character and Haar measure, in either rank order. -/
theorem entrywise_iff (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (μ : letI := F.canonicalTopologicalData.topology; letI := borel F.Carrier
      AdditiveHaarMeasure F.Carrier)
    {n m : ℕ} {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
    (σ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) W) (P : ℂ[X]) :
    IsPadicSymmetricLPolynomial F ψ μ π σ P ↔
    IsPadicSymmetricLPolynomial F ψ μ (π.comp (entrywiseAut c (n + 1)).toMonoidHom)
      (σ.comp (entrywiseAut c (m + 1)).toMonoidHom) P := by
  let := F.canonicalTopologicalData.topology
  let := F.canonicalTopologicalData.valuativeRel
  let := F.canonicalTopologicalData.localField
  let χ := ψ.comapSurjective c.toRingEquiv.toAddMonoidHom hcont c.surjective
  obtain ⟨a, ha⟩ := F.canonicalTopologicalData.exists_unit_scale_eq ψ χ
  have hψ (x : F.Carrier) : ψ (padicAut F c hcont x) = ψ.scale a x := by
    rw [ha]
    rfl
  exact (RankinSelberg.FieldTransport.isPadicSymmetricLPolynomial_comp_iff
    (F := F) (E := F) (f := padicAut F c hcont) (ψ := ψ.scale a) (ψ' := ψ)
    (ν := μ) (ν' := μ) hψ (map_additiveHaar F c hc hcont μ).symm π σ P).trans
      (RankinSelberg.Padic.isPadicSymmetricLPolynomial_characterChange F ψ a μ _ _ P).symm

/-- Apply the pinned Gelfand–Kazhdan equivalence to the twisted representation
and evaluate the intertwining relation after another coefficient involution. -/
def dualPinnedEquiv {E : Type u} [Field E] [Algebra K E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (s : E ≃ₐ[K] E) (hs : s * s = 1) (hcont : Continuous s)
    {n : ℕ} {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n E) V) (hn : 0 < n)
    (ha : IsAdmissible π) (hi : π.IsIrreducible) :
    Representation.Equiv (π.comp (entrywiseAut s n).toMonoidHom)
      (smoothContragredient (π.comp (glTwist s n hs).toMonoidHom)) := by
  let θ := glTwistContinuous s n hs hcont
  let τ := π.comp θ.toMonoidHom
  let e := ECR.SymmetricBlocks.pinnedDualEquiv s hs τ hn
    (isAdmissible_comp_continuousMulEquiv π θ ha)
    ((isIrreducible_comp_continuousMulEquiv_iff π θ).mpr hi)
  refine Representation.Equiv.mk e.toLinearEquiv (fun g => LinearMap.ext fun x => ?_)
  have h := e.toIntertwiningMap.isIntertwining _ _ (entrywiseAut s n g) x
  change e (π (glTwist s n hs (glTwist s n hs (entrywiseAut s n g))) x) =
    smoothContragredient τ (entrywiseAut s n (entrywiseAut s n g)) (e x) at h
  rw [glTwist_glTwist, ← entrywiseAut_mul_apply, hs, entrywiseAut_one_apply] at h
  exact h

/-- On two tempered irreducibles, the one-block presentations recover the
symmetric integral certificate in both directions. -/
theorem tempered_iff
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n m : ℕ}
    (π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, u, max u v} ℂ (GeneralLinear (n + 1) F.Carrier))
    (σ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, u, max u v} ℂ (GeneralLinear (m + 1) F.Carrier)) (P : ℂ[X])
    (hi : letI := F.canonicalTopologicalData.topology; π.representation.IsIrreducible)
    (ht : letI := F.canonicalTopologicalData.topology
      F.canonicalTopologicalData.IsTempered π.representation)
    (hi' : letI := F.canonicalTopologicalData.topology; σ.representation.IsIrreducible)
    (ht' : letI := F.canonicalTopologicalData.topology
      F.canonicalTopologicalData.IsTempered σ.representation) :
    letI := F.canonicalTopologicalData.topology
    IsBlockPairLPolynomial.{u,v} F ψ ν π σ P ↔
      IsPadicSymmetricLPolynomial F ψ ν.val π.representation σ.representation P := by
  let := F.canonicalTopologicalData.topology
  obtain ⟨d, ⟨a⟩⟩ := TemperedStrict.tempered_single_datum.{u,v} (Nat.succ_pos n) π hi ht
  obtain ⟨e, ⟨b⟩⟩ := TemperedStrict.tempered_single_datum.{u,v} (Nat.succ_pos m) σ hi' ht'
  have hd : d.IsLanglandsQuotient π := ⟨hi, a.toIntertwiningMap, a.surjective⟩
  have he : e.IsLanglandsQuotient σ := ⟨hi', b.toIntertwiningMap, b.surjective⟩
  constructor
  · intro h
    exact (IsPadicSymmetricLPolynomial.congr_equiv a b).mp (h.2.2 d e hd he)
  · intro h
    exact isLanglandsPairLPolynomial_of_standardModule.{u,v,v} F ψ ν.val π σ
      glRegularLanglandsDataUniqueness glRegularLanglandsDataUniqueness d e hd he
      ((IsPadicSymmetricLPolynomial.congr_equiv a b).mpr h)

end PinnedPair

/-- The ordered pair polynomial is preserved by the pinned twist with reversal. -/
theorem pinnedPairTransport : PinnedPairTransport.{u,v,z} := by
  intro p hp F K hK hAlg c hc
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro hcont ψ ν n m hn hm π σ P hi ht hi' ht' hP
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let θ (r : ℕ) := glTwistContinuous c r hc hcont
  let πθ := SmoothRep.pullback (θ (n + 1)) π
  let σθ := SmoothRep.pullback (θ (m + 1)) σ
  have hiπ : πθ.representation.IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff π.representation (θ _)).mpr hi
  have htπ : T.IsTempered πθ.representation :=
    T.isTempered_comp_continuousMulEquiv _ (θ _) ht
  have hiσ : σθ.representation.IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff σ.representation (θ _)).mpr hi'
  have htσ : T.IsTempered σθ.representation :=
    T.isTempered_comp_continuousMulEquiv _ (θ _) ht'
  have hiσd := (SmoothRep.isIrreducible_contragredient_iff
    (compactOpen_cofinal F T _) σ ht'.isAdmissible).mpr hi'
  have hiπd := (SmoothRep.isIrreducible_contragredient_iff
    (compactOpen_cofinal F T _) πθ htπ.isAdmissible).mpr hiπ
  have h := (PinnedPair.tempered_iff.{u,v} F ψ ν π σ.contragredient P
    hi ht hiσd ht'.smoothContragredient).mp hP
  have hswap := (RankinSelberg.Padic.isPadicSymmetricLPolynomial_comm F ψ ν.val _ _ P).mp h
  have hcP := (PinnedPair.entrywise_iff F c hc hcont ψ ν.val _ _ P).mp hswap
  apply (PinnedPair.tempered_iff.{u,v} F ψ ν σθ πθ.contragredient P
    hiσ htσ hiπd htπ.smoothContragredient).mpr
  let a := ECR.SymmetricBlocks.pinnedDualEquiv c hc σ.representation hm ht'.isAdmissible hi'
  let b := PinnedPair.dualPinnedEquiv c hc hcont π.representation hn ht.isAdmissible hi
  exact (IsPadicSymmetricLPolynomial.congr_equiv a.symm b).mp hcP

end Langlands.Endoscopy.GenericIntertwining
