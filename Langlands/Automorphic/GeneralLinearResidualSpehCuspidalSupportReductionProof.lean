import Langlands.Automorphic.GeneralLinearResidualSpehDatumStatement
import Langlands.Global.Factors.CuspidalSupportExistenceProof
import Langlands.Representation.Parabolic.WholeLeviConjugacyProof
import Langlands.Representation.Classification.HeadDetectingCount
import Langlands.Representation.Tensor.SmoothSubquotients
import Langlands.Automorphic.StableTwist.PrincipalSeriesModel
import Langlands.Representation.Classification.MultisegmentConstituentCentralCharacterProof
import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Automorphic.CuspidalSpectralUniverseLift
import Langlands.Automorphic.CuspidalAdmissible.Existence
import Langlands.Automorphic.CuspidalSlicePresentation
import Langlands.Representation.Induction.BlockEquivalence

/-! # The Speh cuspidal support from the Speh shape of every cuspidal datum

This module proves `GeneralLinearResidualSpehCuspidalSupportReductionStatement.{uV}`: the Speh
shape of the cuspidal data of the noncuspidal discrete summands of `GL_n`
(`GeneralLinearResidualSpehDatumStatement`) gives the cuspidal support of these summands at the
finite places in the Speh order. The proof takes a cuspidal datum from the existence of the
cuspidal support (`Langlands.Global.cuspidalSupportExistence`), reads off a bijection with the
Speh datum from the equality of multisets of classes, and moves the finite induced constituent
along it: first by reordering the blocks (the normalized products in two orders have the same
Jordan–Hölder factors), then by replacing every block by an equivalent cuspidal realization
(equivalent realizations have equivalent irreducible local components). The paired Markdown
describes the route and the sources. -/

noncomputable section

set_option autoImplicit false

universe uV uP uQ

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open CompletionPadic (padicField)
open Correspondence (AutomorphicObject IsSubquotientOf)
open GeneralLinear (BlockShape)

/-- An irreducible subquotient of the normalized product of irreducible admissible factors is
a subquotient of the normalized product of the reordered factors. -/
theorem isSubquotientOf_normalizedProductInduced_permute {p : ℕ} [Fact p.Prime]
    (K : PadicField.{0} p) {n : ℕ} (hn : 0 < n) (B : BlockShape n)
    (e : Equiv.Perm (Fin B.length)) :
    letI := K.canonicalTopologicalData.topology
    letI := K.canonicalTopologicalData.generalLinearTopologicalGroup n
    ∀ (U : ∀ i, SmoothRep.{0, 0, 0} ℂ (GeneralLinear (B.size i) K.Carrier)),
      (∀ i, (U i).IsIrreducible) → (∀ i, (U i).IsAdmissible) →
      ∀ (X : SmoothRep.{0, 0, 0} ℂ (GeneralLinear n K.Carrier)), X.IsIrreducible →
        IsSubquotientOf (K.canonicalNormalizedProductInduced B (fun i => (U i).representation))
          X.representation →
        IsSubquotientOf (K.canonicalNormalizedProductInduced (B.permute e)
          (fun j => (U (e j)).representation)) X.representation := by
  let := K.canonicalTopologicalData.topology
  let := K.canonicalTopologicalData.generalLinearTopologicalGroup n
  intro U hirr hadm X hX hsub
  let T := K.canonicalTopologicalData
  have hJH := Parabolic.WholeLeviConjugacyProof.permutedProducts K T hn B e U hirr hadm
  let I₁ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear n K.Carrier) :=
    SmoothRep.of (T.normalizedProductInduced B (fun i => (U i).representation))
      (T.isSmooth_normalizedProductInduced B _)
  let I₂ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear n K.Carrier) :=
    SmoothRep.of (T.normalizedProductInduced (B.permute e) (fun j => (U (e j)).representation))
      (T.isSmooth_normalizedProductInduced (B.permute e) _)
  have h₁ : I₁.HasFiniteLength :=
    Parabolic.WholeLeviConjugacyProof.productInduced_finiteLength K T B U hirr hadm
  have h₂ : I₂.HasFiniteLength :=
    Parabolic.WholeLeviConjugacyProof.productInduced_finiteLength K T (B.permute e)
      (fun j => U (e j)) (fun j => hirr (e j)) (fun j => hadm (e j))
  have hs : SmoothRep.IsSubquotient X I₁ := by
    obtain ⟨S, q, hq⟩ := hsub
    exact SmoothRep.isSubquotient_iff_representation.mpr ⟨S, q, hq⟩
  obtain ⟨S, q, hq⟩ := SmoothRep.isSubquotient_iff_representation.mp
    (Classification.HeadDetectingCount.isSubquotient_of_haveSameJordanHolderFactors
      h₁ h₂ hJH hX hs)
  exact ⟨S, q, hq⟩

/-- The reordering of the normalized product of irreducible admissible smooth factors, for
plain representations: an irreducible smooth subquotient of the product is one of the
reordered product. -/
theorem isSubquotientOf_canonicalNormalizedProductInduced_permute {p : ℕ} [Fact p.Prime]
    (K : PadicField.{0} p) {n : ℕ} (hn : 0 < n) (B : BlockShape n)
    (e : Equiv.Perm (Fin B.length)) {W : Fin B.length → Type} [instW : ∀ i, AddCommGroup (W i)]
    [instM : ∀ i, Module ℂ (W i)]
    (σ : ∀ i, Representation ℂ (GeneralLinear (B.size i) K.Carrier) (W i))
    (hs : letI := K.canonicalTopologicalData.topology; ∀ i, IsSmooth (σ i))
    (hirr : ∀ i, (σ i).IsIrreducible)
    (hadm : letI := K.canonicalTopologicalData.topology; ∀ i, IsAdmissible (σ i))
    {Wπ : Type} [AddCommGroup Wπ] [Module ℂ Wπ]
    (π : Representation ℂ (GeneralLinear n K.Carrier) Wπ)
    (hπs : letI := K.canonicalTopologicalData.topology; IsSmooth π) (hπ : π.IsIrreducible)
    (hsub : IsSubquotientOf (K.canonicalNormalizedProductInduced B σ) π) :
    IsSubquotientOf (@PadicField.canonicalNormalizedProductInduced p _ K n (B.permute e)
      (fun j => W (e j)) (fun j => instW (e j)) (fun j => instM (e j)) (fun j => σ (e j))) π := by
  let := K.canonicalTopologicalData.topology
  exact isSubquotientOf_normalizedProductInduced_permute K hn B e
    (fun i => SmoothRep.of (σ i) (hs i)) hirr hadm (SmoothRep.of π hπs) hπ hsub

/-- The reordering of normalized products in the shape of finite induced constituents: an
irreducible smooth subquotient of `i(σ_1, …, σ_k)` is one of `i(σ_(e 1), …, σ_(e k))`. -/
theorem isSubquotientOf_canonicalNormalizedProductInduced_reorder {p : ℕ} [Fact p.Prime]
    (K : PadicField.{0} p) {r k : ℕ} {m : Fin k → ℕ} (hm : ∑ i, (m i + 1) = r + 1)
    (e : Equiv.Perm (Fin k)) (hm' : ∑ i, (m (e i) + 1) = r + 1)
    {W : Fin k → Type} [instW : ∀ i, AddCommGroup (W i)] [instM : ∀ i, Module ℂ (W i)]
    (σ : ∀ i, Representation ℂ (GeneralLinear (m i + 1) K.Carrier) (W i))
    (hs : letI := K.canonicalTopologicalData.topology; ∀ i, IsSmooth (σ i))
    (hirr : ∀ i, (σ i).IsIrreducible)
    (hadm : letI := K.canonicalTopologicalData.topology; ∀ i, IsAdmissible (σ i))
    {Wπ : Type} [AddCommGroup Wπ] [Module ℂ Wπ]
    (π : Representation ℂ (GeneralLinear (r + 1) K.Carrier) Wπ)
    (hπs : letI := K.canonicalTopologicalData.topology; IsSmooth π) (hπ : π.IsIrreducible)
    (hsub : IsSubquotientOf (K.canonicalNormalizedProductInduced
      ⟨k, fun i => m i + 1, fun _ => Nat.succ_pos _, hm⟩ σ) π) :
    IsSubquotientOf (@PadicField.canonicalNormalizedProductInduced p _ K (r + 1)
      ⟨k, fun i => m (e i) + 1, fun _ => Nat.succ_pos _, hm'⟩ (fun i => W (e i))
      (fun i => instW (e i)) (fun i => instM (e i)) (fun i => σ (e i))) π :=
  isSubquotientOf_canonicalNormalizedProductInduced_permute K (Nat.succ_pos r)
    ⟨k, fun i => m i + 1, fun _ => Nat.succ_pos _, hm⟩ e σ hs hirr hadm π hπs hπ hsub

section LocalEquiv

attribute [local instance] subquotientRationalGroup subquotientContinuousGroup
  subquotientSmoothGroup subquotientFormGroup subquotientStableGroup subquotientRealizationGroup
  padicCategoryLocalSpaceAddCommGroup

attribute [local instance] residualSpehGeneralLinearTopology

/-- Two presentations of equivalent cuspidal realizations, in any two factor universes, have
equivalent irreducible local components. -/
theorem nonempty_localComponent_equiv_of_isoClass_eq {F : Type} [Field F] [NumberField F]
    [CompactSpace (AdeleQuotient F)] {r : ℕ} {T T' : CuspidalOperatorRealization F r}
    (hcl : T.isoClass = T'.isoClass) (P : CuspidalSpectralPresentation.{0, uP} T)
    (Q : CuspidalSpectralPresentation.{0, uQ} T') (v : FinitePlace F)
    (hP : (P.localComponent v).IsIrreducible) (hQ : (Q.localComponent v).IsIrreducible) :
    Nonempty ((P.localComponent v).representation.Equiv (Q.localComponent v).representation) := by
  obtain ⟨e⟩ := (CuspidalOperatorRealization.isoClass_eq_iff (S := T) (T := T')).mp hcl
  obtain ⟨e₁⟩ := (((P.transport e).localComponent v).isoClass_eq_iff (P.localComponent v)).mp
    (P.transport_localComponent_isoClass e v)
  have hP' : ((P.transport e).localComponent v).IsIrreducible :=
    (Langlands.isIrreducible_iff_of_equiv e₁.symm).mp hP
  obtain ⟨e₂⟩ := (P.transport e).nonempty_localComponent_equiv Q v hP' hQ
  exact ⟨e₁.symm.trans e₂⟩

/-- A finite induced constituent of cuspidal data stays one when every block is replaced by
an equivalent cuspidal realization of the same rank, with any presentations. -/
theorem isFiniteInducedConstituent_of_isoClass_eq {F : Type} [Field F] [NumberField F]
    [CompactSpace (AdeleQuotient F)] {r k : ℕ} {m : Fin k → ℕ} (hm : ∑ i, (m i + 1) = r + 1)
    {T T' : ∀ i, CuspidalOperatorRealization F (m i)}
    (P : ∀ i, CuspidalSpectralPresentation.{0, uP} (T i))
    (h : ∀ i, HasIrreducibleAdmissibleComponents (P i))
    (P' : ∀ i, CuspidalSpectralPresentation.{0, uQ} (T' i))
    (h' : ∀ i, HasIrreducibleAdmissibleComponents (P' i))
    (hcl : ∀ i, (T i).isoClass = (T' i).isoClass) (Q : IrreducibleOperatorSubquotient F r)
    (hc : IsFiniteInducedConstituent hm P h Q) : IsFiniteInducedConstituent hm P' h' Q := by
  obtain ⟨A, S₀, hAsub, hAfix, hAemb⟩ := hc
  refine ⟨A, S₀, fun v => ?_, hAfix, hAemb⟩
  exact StableTwist.isSubquotientOf_of_equiv_left
    ((padicField v).canonicalTopologicalData.normalizedProductInducedEquiv
      ⟨k, fun i => m i + 1, fun _ => Nat.succ_pos _, hm⟩
      (fun i => (nonempty_localComponent_equiv_of_isoClass_eq (hcl i) (P i) (P' i) v (h i v).1
        (h' i v).1).some)) (hAsub v)

/-- A finite induced constituent of cuspidal data is one of the reordered data. -/
theorem isFiniteInducedConstituent_permute {F : Type} [Field F] [NumberField F]
    [CompactSpace (AdeleQuotient F)] {r k : ℕ} {m : Fin k → ℕ} (hm : ∑ i, (m i + 1) = r + 1)
    {T : ∀ i, CuspidalOperatorRealization F (m i)}
    (P : ∀ i, CuspidalSpectralPresentation.{0, uP} (T i))
    (h : ∀ i, HasIrreducibleAdmissibleComponents (P i)) (e : Equiv.Perm (Fin k))
    (hm' : ∑ i, (m (e i) + 1) = r + 1) (Q : IrreducibleOperatorSubquotient F r)
    (hc : IsFiniteInducedConstituent hm P h Q) :
    IsFiniteInducedConstituent (m := fun i => m (e i)) hm' (fun i => P (e i))
      (fun i => h (e i)) Q := by
  obtain ⟨A, S₀, hAsub, hAfix, hAemb⟩ := hc
  refine ⟨A, S₀, fun v => ?_, hAfix, hAemb⟩
  beta_reduce
  have key := isSubquotientOf_canonicalNormalizedProductInduced_reorder (padicField v) hm e hm'
    (fun i => (((P i).localComponent v).padicObject (h i v).1 (h i v).2).obj.representation)
    (fun i => (((P i).localComponent v).padicObject (h i v).1 (h i v).2).obj.property)
    (fun i => (((P i).localComponent v).padicObject (h i v).1 (h i v).2).property.1)
    (fun i => (((P i).localComponent v).padicObject (h i v).1 (h i v).2).property.2)
    _ (A v).obj.property (A v).property.1 (hAsub v)
  exact key

end LocalEquiv

/-- A finite induced constituent of cuspidal data is one of any data whose blocks are, after
a reordering, equivalent to the given ones, with any presentations. -/
theorem isFiniteInducedConstituent_of_perm_class_eq {F : Type} [Field F] [NumberField F]
    [CompactSpace (AdeleQuotient F)] {r k : ℕ} {m m' : Fin k → ℕ} (hm : ∑ i, (m i + 1) = r + 1)
    (hm' : ∑ i, (m' i + 1) = r + 1)
    {T : ∀ i, CuspidalOperatorRealization F (m i)}
    {T' : ∀ i, CuspidalOperatorRealization F (m' i)}
    (P : ∀ i, CuspidalSpectralPresentation.{0, uP} (T i))
    (h : ∀ i, HasIrreducibleAdmissibleComponents (P i))
    (P' : ∀ i, CuspidalSpectralPresentation.{0, uQ} (T' i))
    (h' : ∀ i, HasIrreducibleAdmissibleComponents (P' i)) (e : Equiv.Perm (Fin k))
    (hcl : ∀ i, (⟨m (e i), (T (e i)).isoClass⟩ : PositiveRankCuspidalClass F) =
      ⟨m' i, (T' i).isoClass⟩)
    (Q : IrreducibleOperatorSubquotient F r)
    (hc : IsFiniteInducedConstituent hm P h Q) : IsFiniteInducedConstituent hm' P' h' Q := by
  have hrank : m' = fun i => m (e i) := funext fun i => (congrArg Sigma.fst (hcl i)).symm
  subst hrank
  have hcl' : ∀ i, (T (e i)).isoClass = (T' i).isoClass := fun i =>
    eq_of_heq (Sigma.mk.inj_iff.mp (hcl i)).2
  exact isFiniteInducedConstituent_of_isoClass_eq (m := fun i => m (e i)) hm'
    (fun i => P (e i)) (fun i => h (e i)) P' h' hcl' Q
    (isFiniteInducedConstituent_permute hm P h e hm' Q hc)

/-- Every cuspidal realization has a spectral presentation, with factors in any universe,
whose finite local components are irreducible and admissible. -/
theorem exists_presentation_hasIrreducibleAdmissibleComponents {F : Type} [Field F]
    [NumberField F] [CompactSpace (AdeleQuotient F)] {d : ℕ} (S : CuspidalOperatorRealization F d) :
    ∃ Q₀ : CuspidalSpectralPresentation.{0, uV} S, HasIrreducibleAdmissibleComponents Q₀ := by
  obtain ⟨A₀, hA₀⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence F d S
  obtain ⟨Q₀', hQ₀'⟩ := S.exists_presentation_of_finiteSlice A₀ hA₀.1 hA₀.2
  exact ⟨Q₀'.universeLift.{uV}, fun v =>
    ⟨(Q₀'.universeLift_localComponent_isIrreducible_iff v).mpr (hQ₀' v).1,
      (Q₀'.universeLift_localComponent_isAdmissible_iff v).mpr (hQ₀' v).2⟩⟩

/-- **The Speh cuspidal support from the Speh shape of every cuspidal datum.** -/
theorem generalLinearResidualSpehCuspidalSupportReduction :
    GeneralLinearResidualSpehCuspidalSupportReductionStatement.{uV} := by
  classical
  intro hD F _ _ _ r P hP hnc Q j hQ
  obtain ⟨k, n, hn, T, Ps, h, hc⟩ := cuspidalSupportExistence.{0} F r Q
  obtain ⟨m, d, S, hm, hS, hmult⟩ := hD F r P hP hnc Q j hQ k n hn T Ps h hc
  rw [Fin.univ_val_map, Fin.univ_val_map] at hmult
  obtain ⟨e, he⟩ := Classification.exists_equiv_of_ofFn_eq _ _ hmult
  have hkm : k = m := by simpa using Fintype.card_congr e
  subst hkm
  have hcl : ∀ i, (⟨n (e.symm i), (T (e.symm i)).isoClass⟩ : PositiveRankCuspidalClass F) =
      ⟨d, (S.heckeDeterminantTwist (spehBlockCharacter F k i)).isoClass⟩ := by
    intro i
    have hi := he (e.symm i)
    rwa [Equiv.apply_symm_apply] at hi
  have hd : ∑ _i : Fin k, (d + 1) = r + 1 := by
    rw [← hn, ← Equiv.sum_comp e.symm (fun i => n i + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : n (e.symm i) = d := congrArg Sigma.fst (hcl i)
    rw [hi]
  obtain ⟨Q₀, hQ₀⟩ := exists_presentation_hasIrreducibleAdmissibleComponents.{uV} S
  exact ⟨k, d, hd, S, Q₀, hQ₀, hm, hS,
    isFiniteInducedConstituent_of_perm_class_eq (m' := fun _ => d) hn hd Ps h _ _ e.symm hcl Q
      hc⟩

end Langlands.Automorphic.DiscreteHeckeIsolation
