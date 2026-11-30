import Langlands.Automorphic.GeneralLinearCanonicalCuspidalLocalGenericityStatement
import Langlands.Automorphic.CuspidalWhittaker.LocalFunctional
import Langlands.Representation.Whittaker.PadicCharacterIndependence
import Langlands.Global.FiniteAdelicGL.PadicComparison
import Langlands.Automorphic.GeneralLinearCanonicalCuspidalSummandRealizationProof
import Langlands.Automorphic.CuspidalAdmissible.Existence
import Langlands.Automorphic.CuspidalSlicePresentation
import Langlands.TraceFormula.IsotypicTrace.OccurrenceReduction
import Langlands.TraceFormula.IsotypicTrace.PlaceProduct
import Langlands.TraceFormula.IsotypicTrace.RestrictAction
import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Global.AdelesSecondCountable

/-!
# Local genericity of the summands of the canonical cuspidal `L²([GL_n])`: proof

This module proves `GeneralLinearCanonicalCuspidalLocalGenericityStatement`
(`generalLinearCanonicalCuspidalLocalGenericity`). Let `P` be an irreducible closed invariant
subspace of the cuspidal subspace of the canonical `L²([GL_{r+1}])` over a number field `E`,
`p` a finite place, and `ρ` an irreducible admissible representation of `GL_{r+1}(E_p)` with a
nonzero equivariant linear map `j` into `P`.

1. `P` is the closure of the image of a cuspidal operator realization `S`
   (`DiscreteHeckeIsolation.generalLinearCanonicalCuspidalSummandRealization`).
2. `S` contains an irreducible admissible finite slice
   (`cuspidalIrreducibleAdmissibleFiniteSliceExistence`) with a spectral presentation whose
   local component `L` at `p` is irreducible, admissible and cuspidal
   (`CuspidalOperatorRealization.exists_presentation_of_finiteSlice`). Its inclusion into the
   forms of `S`, followed by the class map of `S`, is a nonzero equivariant map `j₀ : L → P`.
3. The abstract isotypy theorem `TraceFormula.IsotypicTrace.isotypic_of_occurrence`, applied
   to the restriction of the right regular representation to `P`, gives `ρ ≅ L`.
4. `L` has a nonzero Whittaker functional for the standard character of `E_p`
   (`CuspidalWhittaker.exists_localWhittakerFunctional`). Its pullback to `ρ` makes `ρ` generic
   for every nontrivial unitary additive character
   (`isGeneric_of_localCharacter_functional`, from
   `PadicField.TopologicalData.isGeneric_of_functional_trivialOnIntegers`).

See `GeneralLinearCanonicalCuspidalLocalGenericityProof.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis

namespace Langlands.Automorphic

section Character

variable {E : Type} [Field E] [NumberField E] {p : Langlands.Global.FinitePlace E} {r : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An irreducible admissible representation of `GL_{r+1}(E_p)` with a nonzero Whittaker
functional for the standard local character `CuspidalWhittaker.localCharacter E p` is generic
for every nontrivial unitary additive character of `E_p`. -/
theorem isGeneric_of_localCharacter_functional
    (ρ : Representation ℂ (GeneralLinear (r + 1) (FiniteCompletion E p)) V)
    (hI : ρ.IsIrreducible) (hA : IsAdmissible ρ)
    (ℓ : Module.Dual ℂ V) (hℓ : ℓ ≠ 0)
    (heq : ∀ (u : GeneralLinear.upperUnipotent (r + 1) (FiniteCompletion E p)) (x : V),
      ℓ (ρ u.val x) =
        (CuspidalWhittaker.localCharacter E p (∑ i : Fin r, u.val i.castSucc i.succ) : ℂ) * ℓ x)
    (ψ : UnitaryAdditiveCharacter (FiniteCompletion E p)) :
    Whittaker.IsGeneric ψ r ρ := by
  let T := (CompletionPadic.padicField p).canonicalTopologicalData
  let Q : TopologicalSpace (FiniteCompletion E p) → Prop := fun t =>
    let := t
    IsAdmissible ρ → ∀ ψ : UnitaryAdditiveCharacter (FiniteCompletion E p),
      Whittaker.IsGeneric ψ r ρ
  have hχ : CuspidalWhittaker.localCharacter E p ≠ 1 := by
    intro h
    obtain ⟨t, ht⟩ := CuspidalWhittaker.exists_localCharacter_ne_one E p
    exact ht (by rw [h, AddChar.one_apply])
  have hcan : Q T.topology := fun hA' ψ' =>
    T.isGeneric_of_functional_trivialOnIntegers ρ (CuspidalWhittaker.localCharacter E p) hχ
      (fun x hx => CuspidalWhittaker.localCharacter_eq_one E
        ((FiniteAdelicGL.mem_localIntegers_iff_canonical E p x).mpr hx)) ℓ hℓ heq ψ' hI hA'
  exact (congrArg Q (CompletionPadic.completion_topology_eq p)).mpr hcan hA ψ

end Character

section Main

variable {E : Type} [Field E] [NumberField E] {p : Langlands.Global.FinitePlace E} {r : ℕ}

local instance canonicalCuspidalGenericityProofIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance canonicalCuspidalGenericityProofSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

attribute [local instance] Langlands.Automorphic.localRealizationRationalAddCommGroup
  Langlands.Automorphic.localRealizationContinuousAddCommGroup
  Langlands.Automorphic.localRealizationSmoothAddCommGroup
  Langlands.Automorphic.localRealizationFormsAddCommGroup
  Langlands.Automorphic.LocalRealization.localRealizationSpaceAddCommGroup

local instance canonicalCuspidalGenericityProofSpace {F : Type} [Field F] [NumberField F]
    {n : ℕ} (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

/-- General linear groups over second countable topological rings are second countable. -/
theorem generalLinear_secondCountableTopology (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [SecondCountableTopology R] (n : ℕ) :
    SecondCountableTopology (Matrix.GeneralLinearGroup (Fin n) R) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) R) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → R))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

/-- Inclusion of local realizations commutes with the local actions. -/
theorem localRealization_inclusion_representation {L M : LocalRealization E (r + 1) p}
    (h : L.toSubmodule ≤ M.toSubmodule) (g : FiniteLocalGL E (r + 1) p) (x : L.Space) :
    Submodule.inclusion h (L.representation g x) = M.representation g (Submodule.inclusion h x) :=
  rfl

set_option maxHeartbeats 1000000 in
/-- Local genericity of the irreducible summands of the canonical cuspidal `L²([GL_{r+1}])`. -/
theorem generalLinearCanonicalCuspidalLocalGenericity :
    GeneralLinearCanonicalCuspidalLocalGenericityStatement := by
  intro E _ _ r hG R P hPirr hPc p V _ _ ρ hρI hρA j hj0 hjP hj ψ
  have : CompactSpace (AdeleQuotient E) := compactSpace_adeleQuotient E
  -- the summand is the closure of a faithful image of a cuspidal operator realization
  obtain ⟨S, jS, hjSinj, -, hjSP, hjSeq⟩ :=
    DiscreteHeckeIsolation.generalLinearCanonicalCuspidalSummandRealization E r P hPirr hPc
  -- an irreducible admissible finite slice and its Flath presentation
  obtain ⟨A, hAI, hAA⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence E r S
  obtain ⟨Q, hQ⟩ := S.exists_presentation_of_finiteSlice A hAI hAA
  let L := Q.localComponent p
  -- the known occurrence of `L` in `P`
  have hLle : L.toSubmodule ≤ (S.realization.toFiniteRealization.toLocal E (r + 1) p).toSubmodule :=
    fun x hx => Q.finiteSlice.le_image (Q.presentation.localComponent_le Q.finiteSlice.nonzero p hx)
  let eS := S.realization.localFormEquiv p
  let j₀ : L.Space →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E))) :=
    jS ∘ₗ eS.symm.toLinearMap ∘ₗ Submodule.inclusion hLle
  have hj₀ : ∀ g x, j₀ (L.representation g x) =
      R (ofPlace E _ (.inr p) ((Langlands.TraceFormula.localGLEquiv E (r + 1) (.inr p)).symm g))
        (j₀ x) := by
    intro g x
    have h1 := congrArg (fun y => jS (eS.symm y))
      (localRealization_inclusion_representation hLle g x)
    have h2 := congrArg jS (Representation.IntertwiningMap.isIntertwining _ _ eS.symm.toIntertwiningMap g
      (Submodule.inclusion hLle x))
    have h3 := hjSeq p g (eS.symm (Submodule.inclusion hLle x))
    exact h1.trans (h2.trans h3)
  have hj₀P : ∀ x, j₀ x ∈ P := fun x => by
    rw [← hjSP]
    exact (LinearMap.range jS).le_topologicalClosure ⟨_, rfl⟩
  have hj₀0 : j₀ ≠ 0 := by
    obtain ⟨x, hx⟩ := CuspidalWhittaker.exists_ne_zero_of_ne_bot L (Q.localComponent_ne_bot p)
    intro h
    apply hx
    have hinj : Function.Injective j₀ :=
      hjSinj.comp (eS.symm.injective.comp (Submodule.inclusion_injective hLle))
    exact hinj (by rw [h, LinearMap.zero_apply, map_zero])
  -- the abstract isotypy theorem on the summand
  have hPc' : CompleteSpace P := hPirr.1.completeSpace_coe
  let π := canonicalL2BoundedRightAction hG
  have hPinv : ∀ a, ∀ x ∈ P, π a x ∈ P := hPirr.2.2.1
  let πP := TraceFormula.IsotypicTrace.restrictAction π P hPinv
  let ιp : FiniteLocalGL E (r + 1) p →* AdelicGroupPoints E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)) :=
    (ofPlace E _ (.inr p)).comp
      (Langlands.TraceFormula.localGLEquiv E (r + 1) (.inr p)).symm.toMonoidHom
  have htop := FiniteAdelicGL.localGL_flathTopology (F := E) p r
  have : T2Space (FiniteLocalGL E (r + 1) p) := htop.1
  have : LocallyCompactSpace (FiniteLocalGL E (r + 1) p) := htop.2.1
  have : TotallyDisconnectedSpace (FiniteLocalGL E (r + 1) p) := htop.2.2.1
  let : MeasurableSpace (FiniteLocalGL E (r + 1) p) := borel _
  have : BorelSpace (FiniteLocalGL E (r + 1) p) := ⟨rfl⟩
  have : SecondCountableTopology (FiniteCompletion E p) :=
    finiteCompletion_secondCountableTopology E p
  have : SecondCountableTopology (FiniteLocalGL E (r + 1) p) :=
    generalLinear_secondCountableTopology (FiniteCompletion E p) (r + 1)
  have hinner : ∀ a x y, inner ℂ (πP a x) (πP a y) = inner ℂ x y :=
    TraceFormula.IsotypicTrace.restrictAction_inner π P hPinv
      (fun a x y => RestrictionSplitCentre.inner_canonicalL2RightAction hG a x y)
  have hcont : ∀ x, Continuous fun y => πP (ιp y) x := fun x =>
    ((continuous_canonicalL2RightAction_orbit hG (x : Lp ℂ 2 _)).comp
      ((continuous_ofPlace E _ (.inr p)).comp
        (Langlands.TraceFormula.localGLHomeomorph E (r + 1) (.inr p)).symm.continuous)).subtype_mk _
  have hsplit : ∀ a, ∃ y c, a = ιp y * c ∧ ∀ y', ιp y' * c = c * ιp y' := by
    intro a
    obtain ⟨y, c, hyc, hc⟩ := TraceFormula.IsotypicTrace.exists_split E _ p a
    refine ⟨Langlands.TraceFormula.localGLEquiv E (r + 1) (.inr p) y, c, ?_, fun y' => hc _⟩
    have hy : ιp (Langlands.TraceFormula.localGLEquiv E (r + 1) (.inr p) y) =
        ofPlace E _ (.inr p) y :=
      congrArg (ofPlace E _ (.inr p))
        ((Langlands.TraceFormula.localGLEquiv E (r + 1) (.inr p)).symm_apply_apply y)
    exact hyc.trans (congrArg (· * c) hy.symm)
  have hirr := TraceFormula.IsotypicTrace.restrictAction_irreducible π P hPinv hPirr.2.2.2
  let j₀P : L.Space →ₗ[ℂ] P := j₀.codRestrict P hj₀P
  have hj₀P0 : j₀P ≠ 0 := by
    intro h
    apply hj₀0
    refine LinearMap.ext fun x => ?_
    exact congrArg (fun f : L.Space →ₗ[ℂ] P => (f x).1) h
  let jP : V →ₗ[ℂ] P := j.codRestrict P (fun x => hjP ⟨x, rfl⟩)
  have hjP0 : jP ≠ 0 := by
    intro h
    apply hj0
    refine LinearMap.ext fun x => ?_
    exact congrArg (fun f : V →ₗ[ℂ] P => (f x).1) h
  obtain ⟨e, he⟩ := TraceFormula.IsotypicTrace.isotypic_of_occurrence πP ιp L.representation
    Measure.haar hinner hcont hsplit hirr (hQ p).2 (hQ p).1 j₀P
    (fun y x => Subtype.ext (hj₀ y x)) hj₀P0 ρ hρA.1 hρI jP (fun y x => Subtype.ext (hj y x))
    hjP0
  -- the Whittaker functional of the known occurrence, transported to `ρ`
  obtain ⟨ℓ, hℓ0, hℓ⟩ := CuspidalWhittaker.exists_localWhittakerFunctional L
    (Q.localComponent_isCuspidal p) (Q.localComponent_ne_bot p)
  refine isGeneric_of_localCharacter_functional ρ hρI hρA (ℓ ∘ₗ e.toLinearMap) ?_ ?_ ψ
  · intro h
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hℓ0
    apply hy
    have h' := DFunLike.congr_fun h (e.symm y)
    change ℓ (e (e.symm y)) = 0 at h'
    exact (congrArg ℓ (e.apply_symm_apply y)).symm.trans h'
  · intro u x
    change ℓ (e (ρ u.val x)) = _ * ℓ (e x)
    rw [he]
    exact hℓ u (e x)

end Main

end Langlands.Automorphic
