import Langlands.Automorphic.Unramified.CyclicReferenceLift
import Langlands.Automorphic.Unramified.UniquePlaceSigmaLiftIdentification
import Langlands.Correspondence.WeakCyclicBaseChangeSupportUnitarity
import Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeStatement
import Langlands.TraceFormula.CyclicFieldGlobalizationProof
import Langlands.TraceFormula.UnramifiedInfiniteCyclicSplit
import Langlands.Representation.Classification.SegmentSocleDerivativesProof
import Langlands.Representation.Classification.BernsteinOrderZeroPositivity
import Langlands.Representation.Category.UniverseLift
import Langlands.Automorphic.CuspidalSpectralUniverseLift
import Langlands.Automorphic.CuspidalUnitaryForm
import Langlands.Automorphic.LocalComponentCentralCharacter
import Langlands.Automorphic.Unramified.WeakTransfer
import Langlands.Automorphic.IsobaricLocalSupport
import Langlands.VirtualRepresentation.Supercuspidal.FieldTransport

/-! # Reference cuspidal pairs for a unitary supercuspidal class at a unique place -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uK uV uP uR

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.AdelicFunctoriality
open Langlands.Henniart.Numerical Langlands.BaseChange Langlands.GeneralLinear
open Langlands.Correspondence
open scoped FiniteExtension

variable {p : ℕ} [Fact p.Prime]

local instance referencePairTopology (K : PadicField.{uK} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology

local instance referencePairValuativeRel (K : PadicField.{uK} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel

local instance referencePairLocalField (K : PadicField.{uK} p) :
    IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField

local instance referencePairGLT2 (K : PadicField.{uK} p) (n : ℕ) :
    T2Space (GeneralLinear n K.Carrier) :=
  LocalFieldTopology.generalLinear_t2Space K.Carrier n

local instance referencePairGLLocallyCompact (K : PadicField.{uK} p) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n K.Carrier) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace K.Carrier n

local instance referencePairGLTotallyDisconnected (K : PadicField.{uK} p) (n : ℕ) :
    TotallyDisconnectedSpace (GeneralLinear n K.Carrier) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace K.Carrier n

local instance referencePairRationalGroup (M : Type) [Field M] [NumberField M] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions M n) := Submodule.addCommGroup _

local instance referencePairContinuousGroup (M : Type) [Field M] [NumberField M] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions M n) := Submodule.addCommGroup _

local instance referencePairSmoothGroup (M : Type) [Field M] [NumberField M] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions M n) := Submodule.addCommGroup _

local instance referencePairFormsGroup (M : Type) [Field M] [NumberField M] (n : ℕ) :
    AddCommGroup (AutomorphicForms M n) := Submodule.addCommGroup _

local instance referencePairLocalSpace {M : Type} [Field M] [NumberField M]
    {n : ℕ} {v : FinitePlace M} (A : LocalRealization M n v) :
    AddCommGroup A.Space := Submodule.addCommGroup _

/-- An equivalence between the local component at `v`, pulled back along the entrywise map
of a ring isomorphism agreeing with the field identification `α`, and `ρ` makes `ρ` a p-adic
local component of the class. -/
theorem hasPadicLocalComponent_of_mapEquiv {F : Type} [Field F] [NumberField F]
    [CompactSpace (AdeleQuotient F)] {r : ℕ} (T : CuspidalOperatorRealization F r)
    (P : CuspidalSpectralPresentation.{0, uP} T) (v : FinitePlace F)
    (hp : residuePrime v = p) (K : PadicField.{uK} p)
    (α : letI := (padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (padicFieldAt v hp).Carrier)
    (a : K.Carrier ≃+* v.adicCompletion F)
    (ha : ∀ x, a x = (letI := (padicFieldAt v hp).algebra; α x))
    (ρ : SmoothRep.{0, uK, uR} ℂ (GeneralLinear (r + 1) K.Carrier))
    (e : Representation.Equiv ((P.localComponent v).representation.comp
      (Matrix.GeneralLinearGroup.map a.toRingHom)) ρ.representation) :
    T.isoClass.HasPadicLocalComponent.{0, uP, uK, uR} v hp K α ρ := by
  let := (padicFieldAt v hp).algebra
  refine ⟨T, P, rfl, ⟨(equivOfRepresentationEq ?_).trans e⟩⟩
  congr 1
  refine MonoidHom.ext fun g => Units.ext (Matrix.ext fun i j => ?_)
  exact (ha (g i j)).symm

/-- The same conclusion for the universe lift of a presentation, from an equivalence with the
local component of the original presentation. -/
theorem hasPadicLocalComponent_universeLift_of_mapEquiv {F : Type} [Field F] [NumberField F]
    [CompactSpace (AdeleQuotient F)] {r : ℕ} (T : CuspidalOperatorRealization F r)
    (P : CuspidalSpectralPresentation.{0, 0} T) (v : FinitePlace F)
    (hp : residuePrime v = p) (K : PadicField.{uK} p)
    (α : letI := (padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (padicFieldAt v hp).Carrier)
    (a : K.Carrier ≃+* v.adicCompletion F)
    (ha : ∀ x, a x = (letI := (padicFieldAt v hp).algebra; α x))
    (ρ : SmoothRep.{0, uK, uR} ℂ (GeneralLinear (r + 1) K.Carrier))
    (e : Representation.Equiv ((P.localComponent v).representation.comp
      (Matrix.GeneralLinearGroup.map a.toRingHom)) ρ.representation) :
    T.isoClass.HasPadicLocalComponent.{0, uP, uK, uR} v hp K α ρ := by
  apply hasPadicLocalComponent_of_mapEquiv T P.universeLift.{uP} v hp K α a ha ρ
  rw [CuspidalSpectralPresentation.universeLift_localComponent]
  exact (BinaryTensor.compEquiv (P.universeLiftLocalEquiv.{uP} v)
    (Matrix.GeneralLinearGroup.map a.toRingHom)).trans e

set_option maxHeartbeats 4000000 in
/-- **Reference pair of a unitary supercuspidal class.** Let `S` be a cyclic prime-degree step
of p-adic fields with a weak cyclic base change `Ch` certified by σ-lifts, `E/F` a cyclic
extension of number fields of degree `[S.top : S.base]`, unramified at the infinite places,
and `v` a finite place of `F` with a unique place `w` above it, at which the completions are
identified with the fields of `S`. Under the cuspidal cyclic lift with two split supercuspidal
places, every unitary supercuspidal class `π` of `GL_{k+1}(S.base)` is the local support at `v`
of a unitarizable cuspidal class `T` over `F` with a unitarizable weak base change `U` over `E`,
whose local support at `w` is `Ch k π`, and every class of `Ch k π` is unitary. -/
theorem exists_referencePair (S : CyclicPrimeStep.{uK} p) {Ch : CyclicBaseChangeMap.{uK, uV} S}
    (hW : IsWeakCyclicBaseChange S Ch)
    (hcert : ∀ σ : S.Gal, σ ≠ 1 → IsSigmaLiftOnSupercuspidals S.embedding Ch σ)
    (hLift : TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{0, 0, 0})
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)] [IsUnramifiedAtInfinitePlaces F E]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (hdeg : Module.finrank F E = S.degree)
    {v : FinitePlace F} (w : FinitePlacesAbove E v) (hw : ∀ w' : FinitePlacesAbove E v, w' = w)
    (hpF : residuePrime v = p) (hpE : residuePrime w.1 = p)
    (αF : letI := (padicFieldAt v hpF).algebra
      S.base.Carrier ≃ₐ[Padic p] (padicFieldAt v hpF).Carrier)
    (αE : letI := (padicFieldAt w.1 hpE).algebra
      S.top.Carrier ≃ₐ[Padic p] (padicFieldAt w.1 hpE).Carrier)
    (hα : ∀ x : S.base.Carrier,
      αE (S.embedding x) = FiniteExtension.completionMap v w.1 (αF x))
    (k : ℕ) (π : SupercuspidalAutomorphicClass.{uK, uV} S.base k.succPNat)
    (hπ : (supercuspidalSupportDatum S.base ⟨k, π⟩).IsUnitary) :
    ∃ (T : CuspidalOperatorRealization F k) (U : CuspidalOperatorRealization E k)
      (ρF : SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear (k + 1) S.base.Carrier))
      (ρE : SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear (k + 1) S.top.Carrier)),
      T.realization.IsUnitarizable ∧ U.realization.IsUnitarizable ∧
      CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{0, 0, uP, uP}
        U.isoClass T.isoClass ∧
      T.isoClass.HasPadicLocalComponent.{0, uP, uK, max uK uV} v hpF S.base αF ρF ∧
      S.base.canonicalTopologicalData.IsSupercuspidalSupport ρF
        {supercuspidalSupportDatum S.base ⟨k, π⟩} ∧
      U.isoClass.HasPadicLocalComponent.{0, uP, uK, max uK uV} w.1 hpE S.top αE ρE ∧
      S.top.canonicalTopologicalData.IsSupercuspidalSupport ρE
        ((Ch k π).map (supercuspidalSupportDatum S.top)) ∧
      ∀ y ∈ Ch k π, (supercuspidalSupportDatum S.top y).IsUnitary := by
  classical
  obtain ⟨A', rfl⟩ := Quotient.exists_rep π
  have hAu : IsUnitarizable A'.obj.representation := hπ
  obtain ⟨ω, hω, hω1⟩ := Classification.exists_hasScalarCharacter_norm_one_of_isUnitarizable
    S.base S.base.canonicalTopologicalData A'.obj A'.property.1 hAu
  -- the field identifications as homeomorphic ring isomorphisms
  let a : S.base.Carrier ≃+* v.adicCompletion F :=
    letI := (padicFieldAt v hpF).algebra
    αF.toRingEquiv
  let b : S.top.Carrier ≃+* w.1.adicCompletion E :=
    letI := (padicFieldAt w.1 hpE).algebra
    αE.toRingEquiv
  have hab : ∀ x, b (S.embedding x) = FiniteExtension.completionMap v w.1 (a x) := hα
  have ha : Continuous a := by
    let := (padicFieldAt v hpF).algebra
    have h := VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv S.base
      (padicFieldAt v hpF) αF
    rw [← padicFieldAt_topology_eq v hpF] at h
    exact h
  have ha' : Continuous a.symm := by
    let := (padicFieldAt v hpF).algebra
    have h := VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv
      (padicFieldAt v hpF) S.base αF.symm
    rw [← padicFieldAt_topology_eq v hpF] at h
    exact h
  have hb : Continuous b := by
    let := (padicFieldAt w.1 hpE).algebra
    have h := VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv S.top
      (padicFieldAt w.1 hpE) αE
    rw [← padicFieldAt_topology_eq w.1 hpE] at h
    exact h
  have hb' : Continuous b.symm := by
    let := (padicFieldAt w.1 hpE).algebra
    have h := VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv
      (padicFieldAt w.1 hpE) S.top αE.symm
    rw [← padicFieldAt_topology_eq w.1 hpE] at h
    exact h
  -- the representative transported to the completion at `v`
  let aG := fieldEquiv (k + 1) a ha ha'
  let R := A'.obj.representation.comp (fieldEquiv (k + 1) a.symm ha' ha).toMonoidHom
  have hRi : Representation.IsIrreducible R :=
    (isIrreducible_comp_continuousMulEquiv_iff A'.obj.representation
      (fieldEquiv (k + 1) a.symm ha' ha)).mpr A'.property.1
  have hRs : IsSupercuspidal R :=
    isSupercuspidal_comp_fieldEquiv (k + 1) a.symm ha' ha A'.obj.representation A'.property.2
  let ωR : (v.adicCompletion F)ˣ →* ℂˣ := ω.comp (Units.map a.symm.toMonoidHom)
  have hωR : Classification.HasScalarCharacter R GeneralLinear.scalar ωR := by
    intro c y
    have hs : fieldEquiv (k + 1) a.symm ha' ha (GeneralLinear.scalar c) =
        GeneralLinear.scalar (Units.map a.symm.toMonoidHom c) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    change A'.obj.representation (fieldEquiv (k + 1) a.symm ha' ha (GeneralLinear.scalar c)) y = _
    rw [hs]
    exact hω _ y
  -- a generator of `Gal(E/F)` and the split places
  obtain ⟨σ₀, hgen⟩ := IsCyclic.exists_generator (α := E ≃ₐ[F] E)
  have hcyc₀ : IsCyclicAlgebra σ₀ (Module.finrank F E) :=
    isCyclicAlgebra_of_galois_generator σ₀ hgen
  have hσ₀ : σ₀ ≠ 1 := by
    intro h
    have hord := hcyc₀.2.2.2.1
    rw [h, orderOf_one, hdeg] at hord
    have hfin : Finite S.Gal := Nat.finite_of_card_ne_zero S.card_prime.ne_zero
    have : Nontrivial S.Gal := Finite.one_lt_card_iff_nontrivial.mp S.card_prime.one_lt
    obtain ⟨σ, hσ⟩ := exists_ne (1 : S.Gal)
    have h1 := (isCyclicAlgebra_of_ne_one S hσ).2.2.2.1
    rw [← hord] at h1
    exact hσ (orderOf_eq_one_iff.mp h1)
  have hInf := TraceFormula.unramifiedInfiniteCyclicSplit F E σ₀ (Module.finrank F E) hcyc₀
  obtain ⟨v₁, -, -, hs₁⟩ := TraceFormula.exists_cyclicShiftSplit_finite σ₀ _ hcyc₀ {v} 0
  obtain ⟨v₂, hv₂, -, hs₂⟩ := TraceFormula.exists_cyclicShiftSplit_finite σ₀ _ hcyc₀ {v, v₁} 0
  obtain ⟨vaux, hvaux, -, -⟩ :=
    TraceFormula.exists_cyclicShiftSplit_finite σ₀ _ hcyc₀ {v, v₁, v₂} 0
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₂ hvaux
  -- the reference cuspidal presentation over `F`
  obtain ⟨T₀, D₀, hT₀, hD₀, -, hD₁, hD₂, ⟨eR⟩⟩ :=
    exists_unitaryPresentation_localComponent_equiv v v₁ v₂ vaux hvaux.1 hvaux.2.1 hvaux.2.2
      R hRi hRs ωR hωR (fun c => hω1 _)
  -- its cyclic lift over `E`
  obtain ⟨U, Q, hU, hWeak, -, -, hQlift, hQ⟩ := hLift F E σ₀ (Module.finrank F E) hcyc₀ hInf k
    T₀ D₀ hT₀ hD₀ v₁ v₂ (Ne.symm hv₂.2) hs₁ hs₂ hD₁ hD₂
  have hTensor : IsLiftAtDistinguishedTensor w hw σ₀ (Module.finrank F E)
      (D₀.localComponent v) (Q.localComponent w.1) := hQlift v w hw
  -- the certified σ-lift at the corresponding automorphism of `S.top`
  let τw := uniquePlaceCompletionAutEquiv w hw σ₀
  have hτw : τw ≠ 1 := fun h =>
    hσ₀ ((uniquePlaceCompletionAutEquiv w hw).injective (h.trans (map_one _).symm))
  obtain ⟨τ, hτ, I, c, hL, hsupp⟩ :=
    hcert (galoisTransport S w a b hab τw) (galoisTransport_ne_one S w a b hab hτw) k
      (Quotient.mk _ A') A' rfl
  have hτi : τ.IsIrreducible := by
    obtain ⟨_, _, _, _, _, _, hI, _⟩ := hsupp
    exact hI
  let eA : Representation.Equiv ((D₀.localComponent v).representation.comp
      (Matrix.GeneralLinearGroup.map a.toRingHom)) A'.obj.representation :=
    (BinaryTensor.compEquiv eR.symm (Matrix.GeneralLinearGroup.map a.toRingHom)).trans
      (equivOfRepresentationEq
        (MonoidHom.ext fun g => congrArg A'.obj.representation (aG.symm_apply_apply g)))
  obtain ⟨eB⟩ := nonempty_equiv_of_isSigmaLift_uniquePlace S w hw a b ha ha' hb hb' hab σ₀ hσ₀
    hdeg (D₀.localComponent v) (Q.localComponent w.1) (hD₀ v).2 (hQ w.1).2 (hQ w.1).1 hTensor
    A'.obj.representation τ.representation A'.property.1 hτi A'.property.2.1 hτ I c hL ⟨eA⟩
  -- the central character of `τ` is unitary
  have hUu := U.isUnitarizable_of_hasUnitaryCentralCharacter hU
  obtain ⟨χ, hχ1, hχ⟩ := hU
  have hloc := Q.localComponent_hasCentralCharacter w.1 χ hχ
  let ωτ : S.top.Carrierˣ →* ℂˣ :=
    (HeckeCharacter.finiteComponent χ w.1).toMonoidHom.comp (Units.map b.toMonoidHom)
  have hωτ : Classification.HasScalarCharacter τ.representation GeneralLinear.scalar ωτ := by
    intro c y
    obtain ⟨x, rfl⟩ := EquivLike.surjective eB y
    have h1 := Representation.IntertwiningMap.isIntertwining _ _ eB.toIntertwiningMap
      (GeneralLinear.scalar c) x
    change τ.representation (GeneralLinear.scalar c) (eB.toIntertwiningMap x) =
      (ωτ c : ℂ) • eB.toIntertwiningMap x
    rw [← h1]
    have hs : fieldEquiv (k + 1) b hb hb' (GeneralLinear.scalar c) =
        GeneralLinear.scalar (Units.map b.toMonoidHom c) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    change eB.toIntertwiningMap ((Q.localComponent w.1).representation
      (fieldEquiv (k + 1) b hb hb' (GeneralLinear.scalar c)) x) = _
    rw [hs]
    have h2 := LocalRealization.representation_scalar_of_hasCentralCharacter
      (Q.localComponent w.1) χ hloc (Units.map b.toMonoidHom c) x
    rw [show (Q.localComponent w.1).representation
      (GeneralLinear.scalar (Units.map b.toMonoidHom c)) x = _ from h2, map_smul]
    rfl
  have hunit := CyclicPrimeStep.isUnitary_of_isSupercuspidalSupport S hW k (Quotient.mk _ A')
    hsupp hωτ (fun c => (hχ1 _ : ‖((HeckeCharacter.finiteComponent χ w.1
      (Units.map b.toMonoidHom c) : ℂˣ) : ℂ)‖ = 1))
  have hax : ∀ x, a x = (letI := (padicFieldAt v hpF).algebra; αF x) := fun _ => rfl
  have hbx : ∀ x, b x = (letI := (padicFieldAt w.1 hpE).algebra; αE x) := fun _ => rfl
  have hTF : T₀.isoClass.HasPadicLocalComponent.{0, uP, uK, max uK uV} v hpF S.base αF
      A'.obj.universeLift.{uK} :=
    hasPadicLocalComponent_universeLift_of_mapEquiv T₀ D₀ v hpF S.base αF a hax _
      (eA.trans (SmoothRep.universeLiftEquiv.{uK} A'.obj))
  have hUE : U.isoClass.HasPadicLocalComponent.{0, uP, uK, max uK uV} w.1 hpE S.top αE τ :=
    hasPadicLocalComponent_universeLift_of_mapEquiv U Q w.1 hpE S.top αE b hbx τ eB
  have hsingle : S.base.canonicalTopologicalData.IsSupercuspidalSupport
      A'.obj.universeLift.{uK} {supercuspidalSupportDatum S.base ⟨k, Quotient.mk _ A'⟩} :=
    Classification.SegmentSocleDerivativesProof.isSupercuspidalSupport_singleton
      S.base.canonicalTopologicalData (Nat.succ_pos k) rfl A' A'.obj.universeLift.{uK}
      ((SmoothRep.isIrreducible_universeLift_iff A'.obj).mpr A'.property.1)
      (SmoothRep.universeLiftEquiv A'.obj).symm
  have hWBC : CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{0, 0, uP, uP}
      U.isoClass T₀.isoClass :=
    (CuspidalOperatorRealization.IsoClass.isWeakBaseChangeOf_isoClass_iff U T₀).mpr
      ⟨D₀.universeLift.{uP}, Q.universeLift.{uP}, hWeak⟩
  exact ⟨T₀, U, A'.obj.universeLift.{uK}, τ,
    T₀.isUnitarizable_of_hasUnitaryCentralCharacter hT₀, hUu, hWBC, hTF, hsingle, hUE,
    hsupp, hunit⟩

end Langlands.Automorphic.Unramified
