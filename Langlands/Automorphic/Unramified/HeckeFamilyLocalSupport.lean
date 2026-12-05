import Langlands.Automorphic.Unramified.HeckeFamilyEndpoint
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityReduction
import Langlands.Automorphic.RankOneHeckeRealization
import Langlands.Automorphic.LocalDeterminantCharacter
import Langlands.Automorphic.WeakInductionAssociationReduction
import Langlands.Automorphic.IsobaricLocalSupportUniverse
import Langlands.Automorphic.ArithmeticComapSupercuspidalComponentProof
import Langlands.Automorphic.IsobaricLocalSupportUniqueness
import Langlands.Combinatorics.FiniteOccurrenceMatching
import Langlands.Representation.Classification.SegmentSocleDerivativesProof
import Langlands.Representation.Classification.SegmentUniverseLift

/-!
# Local supercuspidal supports of isobaric data with a Hecke family

Isobaric data `D` over a number field `K` whose attached Euler polynomials are, at almost all
places, those of a family `μ` of Hecke characters (`IsobaricData.HasHeckeFamily`) consist of the
rank-one classes `RankOneHecke.cuspidal (μ i)`, by Jacquet–Shalika constituent recovery
(`CuspidalEulerConstituentRecoveryAt`). The local component
of the rank-one presentation of a Hecke character `χ` at a finite place `w` is the character
`χ_w ∘ det`. So a local supercuspidal support of `D` at `w` is the multiset of the classes of
the characters `(μ i)_w`, and two families with a common support have the same local
characters at `w` up to order.
-/

noncomputable section

open scoped BigOperators

universe u uP uQ uV

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace Langlands.Automorphic

open Langlands.Global Langlands.Unramified

/-- Reindexing a finite family along an equivalence does not change the multiset of its
values. -/
private theorem map_univ_val_comp_equiv {α β γ : Type*} [Fintype α] [Fintype β] (c : β → γ)
    (e : α ≃ β) : Finset.univ.val.map (c ∘ e) = Finset.univ.val.map c := by
  rw [← Multiset.map_map]
  congr 1
  have h := Finset.map_val e.toEmbedding Finset.univ
  rw [Finset.univ_map_equiv_to_embedding] at h
  simp at h ⊢

/-- Two finite families with the same multiset of values differ by an equivalence of their
index types. -/
private theorem exists_equiv_of_map_univ_val_eq {r s : ℕ} {α : Type*}
    (f : Fin r → α) (g : Fin s → α) (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : Fin r ≃ Fin s, ∀ i, g (e i) = f i := by
  obtain ⟨e, he⟩ := Combinatorics.exists_equiv_of_ofFn_multiset_eq f g
    (by simpa only [Fin.univ_val_map] using h)
  exact ⟨e, fun i => (he i).symm⟩

namespace IsobaricData

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]

/-- The isobaric data of the rank-one classes of a family of Hecke characters. -/
def rankOneHeckeData {r : ℕ} (μ : Fin r → HeckeCharacter K) : IsobaricData K :=
  Finset.univ.val.map fun i =>
    PositiveRankCuspidalClass.ofFixedRank (RankOneHecke.cuspidal (μ i)).isoClass

/-- Jacquet–Shalika constituent recovery identifies isobaric data with a Hecke family `μ` with
the data of the rank-one classes of the characters `μ i`. -/
theorem eq_rankOneHeckeData_of_hasHeckeFamily
    (hRig : Unramified.CuspidalEulerConstituentRecoveryAt.{u, uV} K)
    {D : IsobaricData K} {r : ℕ} {μ : Fin r → HeckeCharacter K}
    (h : D.HasHeckeFamily.{u, uV} μ) : D = rankOneHeckeData μ := by
  obtain ⟨-, s, hs, S, hS, -, heul⟩ := h
  obtain ⟨k, σ, hσ, t, ht, hts⟩ := hs
  let c : Fin r → PositiveRankCuspidalClass K := fun i =>
    PositiveRankCuspidalClass.ofFixedRank (RankOneHecke.cuspidal (μ i)).isoClass
  let t' : ∀ i, SpectralSystem (FinitePlace K) (c i).rank := fun i =>
    (RankOneHecke.presentation.{u, uV} (μ i)).spectralSystem
  have ht' : ∀ i, PositiveRankCuspidalClass.HasSpectralSystem.{u, uV} (c i) (t' i) :=
    fun i => ⟨_, RankOneHecke.presentation.{u, uV} (μ i), rfl, rfl⟩
  have hsame : (SpectralSystem.finiteSum t).SameEulerPolynomials
      (SpectralSystem.finiteSum t') := by
    refine hts.trans ?_
    filter_upwards [S.eventually_cofinite_notMem] with v hvS
    intro hsv ht'v
    rw [heul v hvS _ (CompletionPadic.valued_uniformizerUnit_padicFieldAt v rfl),
      SpectralSystem.finiteSum_eulerPolynomial t' v ht'v]
    unfold Unramified.HeckeFamily.eulerPolynomial
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (RankOneHecke.presentation_eulerPolynomial.{u, uV} (μ i) v _).symm
  obtain ⟨e, he⟩ := hRig k r σ c t t' ht ht' hsame
  rw [← hσ, show σ = c ∘ e from funext he]
  exact map_univ_val_comp_equiv c e

end IsobaricData

local instance heckeFamilySupportRationalAddCommGroup {M : Type*} [Field M] [NumberField M]
    (n : ℕ) : AddCommGroup (RationalInvariantFunctions M n) := Submodule.addCommGroup _
local instance heckeFamilySupportContinuousAddCommGroup {M : Type*} [Field M] [NumberField M]
    (n : ℕ) : AddCommGroup (ContinuousRationalFunctions M n) := Submodule.addCommGroup _
local instance heckeFamilySupportSmoothAddCommGroup {M : Type*} [Field M] [NumberField M]
    (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions M n) := Submodule.addCommGroup _
local instance heckeFamilySupportFormsAddCommGroup {M : Type*} [Field M] [NumberField M]
    (n : ℕ) : AddCommGroup (AutomorphicForms M n) := Submodule.addCommGroup _
local instance heckeFamilySupportStableAddCommGroup {M : Type*} [Field M] [NumberField M]
    (n : ℕ) : AddCommGroup (StableAutomorphicFunctions M n) := Submodule.addCommGroup _
local instance heckeFamilySupportOperatorSpaceAddCommGroup {M : Type*} [Field M]
    [NumberField M] {n : ℕ} (S : OperatorRealization M n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _
local instance heckeFamilySupportSpaceAddCommGroup {M : Type*} [Field M] [NumberField M]
    {n : ℕ} {v : FinitePlace M} (S : LocalRealization M n v) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

namespace RankOneHecke

section LocalFactor

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]

/-- The local factor at `v` of the rank-one presentation of `χ` acts through the character
`χ_v ∘ det`: it is the twist of the trivial line by this character. -/
theorem presentation_localFactor_apply (χ : HeckeCharacter K) (v : FinitePlace K)
    (g : FiniteLocalGL K (0 + 1) v) (x : (presentation.{u, uP} χ).localFactor v) :
    ((presentation.{u, uP} χ).localFactor v).representation g x =
      (χ.finiteComponent v (Matrix.GeneralLinearGroup.det g) : ℂ) • x := by
  change (χ.finiteLocalDeterminant (0 + 1) v g : ℂ) • x = _
  rw [HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det]

end LocalFactor

section Transport

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]

/-- If two presentations have local factors at `v` acting by scalars `c g` and `c' g`, and
their local components become equivalent after precomposition with `φ`, then `c ∘ φ = c' ∘ φ`
(provided the first local factor is nonzero). -/
theorem scalar_eq_of_localComponent_equiv {r : ℕ} {S S' : CuspidalOperatorRealization L r}
    (P : CuspidalSpectralPresentation.{u, uP} S) (P' : CuspidalSpectralPresentation.{u, uQ} S')
    (v : FinitePlace L) {G : Type*} [Group G] (φ : G →* FiniteLocalGL L (r + 1) v)
    (c c' : FiniteLocalGL L (r + 1) v → ℂ)
    (hc : ∀ g x, (P.localFactor v).representation g x = c g • x)
    (hc' : ∀ g x, (P'.localFactor v).representation g x = c' g • x)
    [Nontrivial (P.localFactor v)]
    (h : Nonempty (Representation.Equiv ((P.localComponent v).representation.comp φ)
      ((P'.localComponent v).representation.comp φ))) :
    ∀ g, c (φ g) = c' (φ g) := by
  obtain ⟨f⟩ := h
  have β : (P.localFactor v).representation.Equiv (P.localComponent v).representation :=
    P.presentation.localComponentEquiv P.finiteSlice.nonzero v
  have β' : (P'.localFactor v).representation.Equiv (P'.localComponent v).representation :=
    P'.presentation.localComponentEquiv P'.finiteSlice.nonzero v
  have F : Representation.Equiv ((P.localFactor v).representation.comp φ)
      ((P'.localFactor v).representation.comp φ) :=
    (representationEquivComp β φ).trans (f.trans (representationEquivComp β' φ).symm)
  intro g
  obtain ⟨x, hx⟩ := exists_ne (0 : P.localFactor v)
  have hFx : F x ≠ 0 := fun h0 => hx (F.injective (h0.trans (map_zero F).symm))
  have h1 := LinearMap.congr_fun (F.isIntertwining' g) x
  change F ((P.localFactor v).representation (φ g) x) =
    (P'.localFactor v).representation (φ g) (F x) at h1
  rw [hc, hc', map_smul] at h1
  exact smul_left_injective ℂ hFx h1

/-- Let `e : L ≃+* K` and `v` a finite place of `L`. If the local components at `v` of the
rank-one presentations of `χ` and `χ'`, pulled back along `e`, become equivalent after
precomposition with a surjective homomorphism, then `χ` and `χ'` have the same local component
at the corresponding place `finitePlaceEquiv e.symm v` of `K`. -/
theorem finiteComponent_eq_of_arithmeticComap_localComponent_equiv
    (χ χ' : HeckeCharacter K) (e : L ≃+* K) (v : FinitePlace L)
    {G : Type*} [Group G] (φ : G →* FiniteLocalGL L (0 + 1) v) (hφ : Function.Surjective φ)
    (h : Nonempty (Representation.Equiv
      ((((presentation.{u, uP} χ).arithmeticComap e).localComponent v).representation.comp φ)
      ((((presentation.{u, uQ} χ').arithmeticComap e).localComponent v).representation.comp
        φ))) :
    χ.finiteComponent (AdelicFunctoriality.finitePlaceEquiv e.symm v) =
      χ'.finiteComponent (AdelicFunctoriality.finitePlaceEquiv e.symm v) := by
  let w := AdelicFunctoriality.finitePlaceEquiv e.symm v
  let ψ := (AdelicGLTransport.localEquiv (0 + 1) e.symm v).symm
  haveI : Nontrivial (((presentation.{u, uP} χ).arithmeticComap e).localFactor v) :=
    inferInstanceAs (Nontrivial (ULift.{uP} ℂ))
  have hval := scalar_eq_of_localComponent_equiv
    ((presentation.{u, uP} χ).arithmeticComap e) ((presentation.{u, uQ} χ').arithmeticComap e)
    v φ (fun g => (χ.finiteComponent w (Matrix.GeneralLinearGroup.det (ψ g)) : ℂ))
    (fun g => (χ'.finiteComponent w (Matrix.GeneralLinearGroup.det (ψ g)) : ℂ))
    (fun g x => presentation_localFactor_apply χ w (ψ g) x)
    (fun g x => presentation_localFactor_apply χ' w (ψ g) x) h
  ext a
  obtain ⟨M, hM⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin (0 + 1)) a
  obtain ⟨g, hg⟩ := hφ (ψ.symm M)
  have := hval g
  simp only [hg, ContinuousMulEquiv.apply_symm_apply, hM] at this
  exact this

open CompletionPadic in
/-- The supercuspidal class of a presentation's local component supplies an attached
supercuspidal representative of that component over the actual completion. -/
private theorem exists_supercuspidalRep_of_localComponent {r : ℕ}
    (S : CuspidalOperatorRealization L r)
    (P : CuspidalSpectralPresentation.{u, uP} S) (v : FinitePlace L)
    (hP : (P.localComponent v).IsSupercuspidal) :
    letI := (padicField v).canonicalTopologicalData.topology
    letI := (padicField v).algebra
    ∃ A : GeneralLinear.SupercuspidalRep.{u, u} (F := (padicField v).Carrier) (n := r + 1),
      S.isoClass.HasPadicLocalComponent.{u, uP, u, u} v rfl (padicField v) AlgEquiv.refl A.obj ∧
      Nonempty (A.obj.representation.Equiv (P.localComponent v).representation) := by
  let Kv := padicField v
  let := Kv.canonicalTopologicalData.topology
  let := Kv.algebra
  obtain ⟨hI, hA, c, hc⟩ := hP
  obtain ⟨A, rfl⟩ := Quotient.exists_rep c
  change Correspondence.automorphicClassOf Kv A.toIrreducibleAdmissible =
    Correspondence.automorphicClassOf Kv ((P.localComponent v).padicObject hI hA) at hc
  obtain ⟨f⟩ := (Correspondence.automorphicClassOf_eq_iff Kv _ _).mp hc
  let g := GeneralLinear.fieldEquiv (r + 1)
    (AlgEquiv.refl : Kv.Carrier ≃ₐ[Padic (residuePrime v)] Kv.Carrier).toRingEquiv
    (VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv Kv Kv AlgEquiv.refl)
    (VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv Kv Kv AlgEquiv.refl.symm)
  have hg : g.toMonoidHom = MonoidHom.id (GeneralLinear (r + 1) Kv.Carrier) :=
    Matrix.GeneralLinearGroup.map_id
  refine ⟨A, ⟨S, P, rfl, ?_⟩, ⟨f⟩⟩
  change Nonempty (Representation.Equiv ((P.localComponent v).representation.comp g.toMonoidHom)
    A.obj.representation)
  simpa only [hg, MonoidHom.comp_id] using
    (show Nonempty ((P.localComponent v).representation.Equiv A.obj.representation) from ⟨f.symm⟩)

end Transport

end RankOneHecke

namespace IsobaricData

section Top

open CompletionPadic RankOneHecke

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]

/-- The pulled-back data of the rank-one classes of a family of Hecke characters. -/
theorem arithmeticComap_rankOneHeckeData {n : ℕ} (μ : Fin n → HeckeCharacter K) (e : L ≃+* K) :
    (rankOneHeckeData μ).arithmeticComap e = Finset.univ.val.map fun i =>
      (PositiveRankCuspidalClass.ofFixedRank (cuspidal (μ i)).isoClass).arithmeticComap e := by
  unfold rankOneHeckeData arithmeticComap
  rw [Multiset.map_map]
  rfl

/-- A local supercuspidal support at `v` of the pulled-back data of the rank-one classes of a
family `μ` of Hecke characters is the multiset of the labels `⟨0, [A i]⟩` of supercuspidal
representations `A i`, each equivalent to the local component at `v` of the pulled-back
rank-one presentation of `μ i`. -/
theorem exists_labels_of_hasLocalSupercuspidalSupport_rankOneHeckeData {n : ℕ}
    (μ : Fin n → HeckeCharacter K) (e : L ≃+* K) (v : FinitePlace L)
    (s : Multiset (Σ k : ℕ,
      Correspondence.SupercuspidalAutomorphicClass.{u, u} (padicField v) k.succPNat))
    (hs : letI := (padicField v).algebra
      HasLocalSupercuspidalSupport.{u, uP, u, u} ((rankOneHeckeData μ).arithmeticComap e)
        v rfl (padicField v) AlgEquiv.refl s) :
    letI := (padicField v).canonicalTopologicalData.topology
    ∃ A : Fin n → GeneralLinear.SupercuspidalRep.{u, u} (F := (padicField v).Carrier)
        (n := 0 + 1),
      s = Finset.univ.val.map (fun i => (⟨0, (A i).isoClass⟩ : Σ k : ℕ,
        Correspondence.SupercuspidalAutomorphicClass.{u, u} (padicField v) k.succPNat)) ∧
      ∀ i, Nonempty ((A i).obj.representation.Equiv
        (((presentation.{u, u} (μ i)).arithmeticComap e).localComponent v).representation) := by
  classical
  let := (padicField v).canonicalTopologicalData.topology
  let := (padicField v).algebra
  choose A hloc hA using fun i : Fin n => exists_supercuspidalRep_of_localComponent
    ((cuspidal (μ i)).arithmeticComap e) ((presentation.{u, u} (μ i)).arithmeticComap e) v
    ((CuspidalSpectralPresentation.arithmeticComap_localComponent_isSupercuspidal_iff _ e v).mpr
      (presentation_localComponent_isSupercuspidal (μ i) _))
  let label (i : Fin n) : Σ k : ℕ,
      Correspondence.SupercuspidalAutomorphicClass.{u, u} (padicField v) k.succPNat :=
    ⟨0, (A i).isoClass⟩
  have ht : HasLocalSupercuspidalSupport.{u, u, u, u} ((rankOneHeckeData μ).arithmeticComap e)
      v rfl (padicField v) AlgEquiv.refl (Finset.univ.val.map label) := by
    refine ⟨n, fun i => (PositiveRankCuspidalClass.ofFixedRank (cuspidal (μ i)).isoClass).arithmeticComap e,
      (arithmeticComap_rankOneHeckeData μ e).symm, fun i => (A i).obj,
      fun i => {label i}, hloc, ?_, ?_⟩
    · intro i
      rw [Multiset.map_singleton]
      exact Classification.SegmentSocleDerivativesProof.isSupercuspidalSupport_singleton
        (padicField v).canonicalTopologicalData (Nat.succ_pos 0) rfl (A i) (A i).obj
        (A i).property.1 (Representation.Equiv.refl _)
    · rw [Finset.sum_eq_multiset_sum]
      have h := Multiset.sum_map_singleton (Multiset.map label Finset.univ.val)
      rw [Multiset.map_map] at h
      exact h.symm
  exact ⟨A, hs.eq ht, hA⟩

/-- If the pulled-back data of the rank-one classes of two families `μ`, `μ'` of Hecke
characters have a common local supercuspidal support at a finite place `v` of `L`, the families
have the same local characters up to order at the corresponding place
`finitePlaceEquiv e.symm v` of `K`. -/
theorem sameFiniteComponentsAt_of_hasLocalSupercuspidalSupport {n n' : ℕ}
    (μ : Fin n → HeckeCharacter K) (μ' : Fin n' → HeckeCharacter K) (e : L ≃+* K)
    (v : FinitePlace L) {p : ℕ} [Fact p.Prime] (hp : residuePrime v = p)
    (s : Multiset (Σ k : ℕ,
      Correspondence.SupercuspidalAutomorphicClass.{u, u} (padicFieldAt v hp) k.succPNat))
    (hs : letI := (padicFieldAt v hp).algebra
      HasLocalSupercuspidalSupport.{u, uP, u, u} ((rankOneHeckeData μ).arithmeticComap e)
        v hp (padicFieldAt v hp) AlgEquiv.refl s)
    (hs' : letI := (padicFieldAt v hp).algebra
      HasLocalSupercuspidalSupport.{u, uQ, u, u} ((rankOneHeckeData μ').arithmeticComap e)
        v hp (padicFieldAt v hp) AlgEquiv.refl s) :
    Unramified.HeckeFamily.SameFiniteComponentsAt μ μ'
      (AdelicFunctoriality.finitePlaceEquiv e.symm v) := by
  subst hp
  let := (padicField v).canonicalTopologicalData.topology
  obtain ⟨A, hsA, hA⟩ := exists_labels_of_hasLocalSupercuspidalSupport_rankOneHeckeData μ e v s hs
  obtain ⟨A', hsA', hA'⟩ :=
    exists_labels_of_hasLocalSupercuspidalSupport_rankOneHeckeData μ' e v s hs'
  obtain ⟨κ, hκ⟩ := exists_equiv_of_map_univ_val_eq _ _ (hsA.symm.trans hsA')
  refine ⟨κ, fun i => ?_⟩
  have hcls : (A' (κ i)).isoClass = (A i).isoClass := eq_of_heq (Sigma.mk.inj (hκ i)).2
  obtain ⟨f⟩ := (GeneralLinear.SupercuspidalRep.isoClass_eq_iff _ _).mp hcls
  obtain ⟨g₁⟩ := hA i
  obtain ⟨g₂⟩ := hA' (κ i)
  have g : Representation.Equiv
      (((presentation.{u, u} (μ i)).arithmeticComap e).localComponent v).representation
      (((presentation.{u, u} (μ' (κ i))).arithmeticComap e).localComponent v).representation :=
    g₁.symm.trans ((GeneralLinear.SupercuspidalRep.equivOfIso f).symm.trans g₂)
  exact finiteComponent_eq_of_arithmeticComap_localComponent_equiv (μ i) (μ' (κ i)) e v
    (MonoidHom.id _) Function.surjective_id ⟨representationEquivComp g (MonoidHom.id _)⟩

end Top

end IsobaricData

end Langlands.Automorphic
