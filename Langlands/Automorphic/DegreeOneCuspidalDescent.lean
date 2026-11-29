import Langlands.Automorphic.CuspidalArithmeticSpectralTransportProof
import Langlands.Automorphic.ArithmeticComapUnitaryCentralCharacterProof
import Langlands.Automorphic.CuspidalAdmissible.Existence
import Langlands.Automorphic.CuspidalPresentationUniverse
import Langlands.Automorphic.CuspidalSlicePresentation
import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Automorphic.Unramified.IsobaricSpectralUniqueness
import Langlands.Automorphic.Unramified.WeakTransfer
import Langlands.Global.AdelicFunctoriality.FinitePlaceEquivUnder
import Langlands.Global.AdelicFunctoriality.Norm
import Langlands.BaseChange.Norm
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.Automorphic.LocalArithmeticTransport
import Langlands.Automorphic.Unramified.CuspidalSpectralAttachmentExistenceProof
import Langlands.Automorphic.Unramified.CuspidalSpectralArithmeticComapProof
import Langlands.Automorphic.Unramified.CyclicStableDescentReductionProof

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

namespace Langlands.Automorphic

open IsDedekindDomain
open scoped NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGLTransport
open Langlands.Global.FiniteAdelicGL Langlands.Unramified
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

local instance degreeOneRationalGroup {F : Type*} [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance degreeOneContinuousGroup {F : Type*} [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance degreeOneSmoothGroup {F : Type*} [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance degreeOneFormsGroup {F : Type*} [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance degreeOneSpaceGroup {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : FinitePlace F} (S : LocalRealization F n v) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

/-- An equivalence between `ρ ∘ a⁻¹` and `τ` is an equivalence between `ρ` and `τ ∘ a`. -/
def degreeOneEquivCompMulEquiv {G H V W : Type*} [Group G] [Group H] [AddCommMonoid V]
    [Module ℂ V] [AddCommMonoid W] [Module ℂ W] {ρ : Representation ℂ G V}
    {τ : Representation ℂ H W} (a : G ≃* H) (X : Representation.Equiv (ρ.comp a.symm.toMonoidHom) τ) :
    ρ.Equiv (τ.comp a.toMonoidHom) :=
  Representation.Equiv.mk X.toLinearEquiv fun g => by
    have hX := X.isIntertwining' (a g)
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at hX
    exact hX

section Places

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E]

omit [NumberField F] in
/-- In degree one, every place above `v` is the place corresponding to `v` under the
isomorphism `algebraMap F E`. -/
theorem degreeOne_placeAbove_eq (e : F ≃+* E) (he : ∀ x, e x = algebraMap F E x)
    (v : FinitePlace F) (w : FinitePlacesAbove E v) :
    w.1 = finitePlaceEquiv e.symm v := by
  have hu := finitePlaceEquiv_under (L := E) e (fun x => by
    rw [he, Algebra.algebraMap_self, RingHom.id_apply]) w.1
  have hw : finitePlaceEquiv e w.1 = v := by
    refine Eq.trans ?_ (hu.trans (finitePlacesAbove_under v w))
    congr 1
  rw [arithmeticPlace_inverse e v]
  exact ((Equiv.symm_apply_eq _).mpr hw.symm).symm

/-- In degree one, the completion map `F_v → E_w` at the corresponding place is the inverse
of the arithmetic completion isomorphism. -/
theorem degreeOne_completionMap_eq (e : F ≃+* E) (he : ∀ x, e x = algebraMap F E x)
    (v : FinitePlace F)
    [(finitePlaceEquiv e.symm v).asIdeal.LiesOver v.asIdeal] (x : v.adicCompletion F) :
    FiniteExtension.completionMap v (finitePlaceEquiv e.symm v) x =
      (finiteCompletionEquiv e.symm v).symm x := by
  have h := (HeightOneSpectrum.denseRange_algebraMap F v).equalizer
    (FiniteExtension.continuous_completionMap v (finitePlaceEquiv e.symm v))
    (continuous_finiteCompletionEquiv_symm e.symm v) (by
      funext a
      simp only [Function.comp_apply, FiniteExtension.completionMap_coe]
      apply (finiteCompletionEquiv e.symm v).injective
      rw [RingEquiv.apply_symm_apply, ← he, finiteCompletionEquiv_coe, RingEquiv.symm_apply_apply])
  exact congrFun h x

end Places

section Presentation

variable {K : Type uF} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]

/-- Every cuspidal operator realization has a spectral presentation, with local carriers in
any prescribed universe, whose local components are irreducible and admissible at every finite
place. -/
theorem CuspidalOperatorRealization.exists_presentation_irreducible_admissible {r : ℕ}
    (S : CuspidalOperatorRealization K r) :
    ∃ D : CuspidalSpectralPresentation.{uF, uV} S,
      ∀ v, (D.localComponent v).IsIrreducible ∧ (D.localComponent v).IsAdmissible := by
  obtain ⟨A, hI, hA⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence K r S
  obtain ⟨P, hP⟩ := S.exists_presentation_of_finiteSlice A hI hA
  exact P.exists_small hP

end Presentation

section DegreeOne

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]

/-- The entrywise topological isomorphism `GL_{r+1}(F_v) ≃ GL_{r+1}(E_w)` induced by the
inverse of the arithmetic completion isomorphism at the place `w` corresponding to `v`. -/
def degreeOneLocalEquiv (e : F ≃+* E) (v : FinitePlace F) (n : ℕ) :
    FiniteLocalGL F n v ≃ₜ* FiniteLocalGL E n (finitePlaceEquiv e.symm v) :=
  BaseChange.generalLinearRingEquiv (finiteCompletionEquiv e.symm v).symm
    (continuous_finiteCompletionEquiv_symm e.symm v) (continuous_finiteCompletionEquiv e.symm v)

omit [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)] in
/-- The arithmetic transport of local inclusions along `e` at `v` and the corresponding place
is given by `degreeOneLocalEquiv`. -/
theorem degreeOneLocalEquiv_localInclusion (e : F ≃+* E) (v : FinitePlace F) (n : ℕ)
    (g : FiniteLocalGL F n v) :
    AdelicGLTransport.finiteEquiv n e (FiniteAdelicGL.localInclusion F n v g) =
      FiniteAdelicGL.localInclusion E n (finitePlaceEquiv e.symm v)
        (degreeOneLocalEquiv e v n g) := by
  have hp : finitePlaceEquiv e (finitePlaceEquiv e.symm v) = v := by
    rw [arithmeticPlace_inverse e v, Equiv.apply_symm_apply]
  have hbe : ∀ x : F, (finiteCompletionEquiv e.symm v).symm (algebraMap F (v.adicCompletion F) x) =
      algebraMap E ((finitePlaceEquiv e.symm v).adicCompletion E) (e x) := by
    intro x
    apply (finiteCompletionEquiv e.symm v).injective
    rw [RingEquiv.apply_symm_apply, finiteCompletionEquiv_coe, RingEquiv.symm_apply_apply]
  exact AdelicGLTransport.finiteEquiv_localInclusion_of_extends n e
    (finitePlaceEquiv e.symm v) hp _ (continuous_finiteCompletionEquiv_symm e.symm v) hbe g

omit [Algebra F E] in
/-- In degree one, the local component at `v` of any presentation of the arithmetic pullback
of `T`, when irreducible, is equivalent to the local component of a presentation of `T` at the
corresponding place, composed with `degreeOneLocalEquiv`. -/
theorem degreeOne_localComponent_equiv_corresponding (e : F ≃+* E) (v : FinitePlace F) {r : ℕ}
    (T : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{uE, uW} T)
    (D : CuspidalSpectralPresentation.{uF, uV} (T.arithmeticComap e))
    (hD : (D.localComponent v).IsIrreducible)
    (hP : (P.localComponent (finitePlaceEquiv e.symm v)).IsIrreducible) :
    Nonempty ((D.localComponent v).representation.Equiv
      ((P.localComponent (finitePlaceEquiv e.symm v)).representation.comp
        (degreeOneLocalEquiv e v (r + 1)).toMonoidHom)) := by
  obtain ⟨X⟩ := CuspidalSpectralPresentation.nonempty_localComponent_equiv_of_arithmeticTransport
    D P v (finitePlaceEquiv e.symm v) e (degreeOneLocalEquiv e v (r + 1)).toMulEquiv
    (degreeOneLocalEquiv_localInclusion e v (r + 1))
    (T.isArithmeticTransport_arithmeticComap e) hD hP
  exact ⟨degreeOneEquivCompMulEquiv (degreeOneLocalEquiv e v (r + 1)).toMulEquiv X⟩

/-- In degree one, for a prime `w'` of `E` above `v` equal to the place corresponding to `v`,
the local component at `v` of any presentation of the arithmetic pullback of `T`, when
irreducible, is equivalent to the local component of a presentation of `T` at `w'` composed
with an entrywise topological isomorphism `GL_{r+1}(F_v) ≃ GL_{r+1}(E_{w'})` given by the
completion map `F_v → E_{w'}`. -/
theorem degreeOne_localComponent_equiv_of_eq (e : F ≃+* E) (he : ∀ x, e x = algebraMap F E x)
    (v : FinitePlace F) (w' : HeightOneSpectrum (𝓞 E)) [w'.asIdeal.LiesOver v.asIdeal]
    (hw' : w' = finitePlaceEquiv e.symm v) {r : ℕ}
    (T : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{uE, uW} T)
    (D : CuspidalSpectralPresentation.{uF, uV} (T.arithmeticComap e))
    (hD : (D.localComponent v).IsIrreducible) (hP : (P.localComponent w').IsIrreducible) :
    ∃ a : FiniteLocalGL F (r + 1) v ≃ₜ* FiniteLocalGL E (r + 1) w',
      (∀ g, a g = Matrix.GeneralLinearGroup.map (FiniteExtension.completionMap v w') g) ∧
      Nonempty ((D.localComponent v).representation.Equiv
        ((P.localComponent w').representation.comp a.toMonoidHom)) := by
  subst hw'
  refine ⟨degreeOneLocalEquiv e v (r + 1), fun g => ?_,
    degreeOne_localComponent_equiv_corresponding e v T P D hD hP⟩
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  exact (degreeOne_completionMap_eq e he v (g i j)).symm

omit [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)] in
/-- The `w`-component of `finiteTensorMap v` after the base change map
`GL_n(F_v) → GL_n(F_v ⊗_F E)` is the entrywise completion map `F_v → E_w`. -/
theorem degreeOne_tensorComponent_baseChange (v : FinitePlace F) (w : FinitePlacesAbove E v)
    (n : ℕ) (g : GeneralLinear n (v.adicCompletion F)) :
    Matrix.GeneralLinearGroup.map
        ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
          (finiteTensorMap v).toRingHom)
        (BaseChange.baseChange (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) n g) =
      Matrix.GeneralLinearGroup.map (FiniteExtension.completionMap v w.1) g := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  show finiteTensorMap v (algebraMap (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) (g i j)) w =
    FiniteExtension.completionMap v w.1 (g i j)
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    finiteTensorMap_tmul, map_one, mul_one]

/-- In degree one, the local component at `v` of any presentation of the arithmetic pullback
of `T` is the local component at `w` of a presentation of `T`, composed with an entrywise
topological isomorphism `GL_{r+1}(F_v) ≃ GL_{r+1}(E_w)`; this isomorphism is the composite of
the base change map `GL_{r+1}(F_v) → GL_{r+1}(F_v ⊗_F E)` with the `w`-component of
`finiteTensorMap v`. -/
theorem degreeOne_localComponent_equiv (e : F ≃+* E) (he : ∀ x, e x = algebraMap F E x)
    (v : FinitePlace F) (w : FinitePlacesAbove E v) {r : ℕ}
    (T : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{uE, uW} T)
    (D : CuspidalSpectralPresentation.{uF, uV} (T.arithmeticComap e))
    (hD : (D.localComponent v).IsIrreducible) (hP : (P.localComponent w.1).IsIrreducible) :
    ∃ a : FiniteLocalGL F (r + 1) v ≃ₜ* FiniteLocalGL E (r + 1) w.1,
      (∀ g, Matrix.GeneralLinearGroup.map
          ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
            (finiteTensorMap v).toRingHom)
          (BaseChange.baseChange (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) (r + 1) g) =
        a g) ∧
      Nonempty ((D.localComponent v).representation.Equiv
        ((P.localComponent w.1).representation.comp a.toMonoidHom)) := by
  have : w.1.asIdeal.LiesOver v.asIdeal := w.2
  obtain ⟨a, ha, hX⟩ := degreeOne_localComponent_equiv_of_eq e he v w.1
    (degreeOne_placeAbove_eq e he v w) T P D hD hP
  exact ⟨a, fun g => (degreeOne_tensorComponent_baseChange v w (r + 1) g).trans (ha g).symm, hX⟩

/-- **Global degree-one descent with its local component.** In an extension of degree one,
every cuspidal realization `T` over `E` with unitary central character descends to a cuspidal
realization `S` over `F` with unitary central character whose class has the class of `T` as
weak base change, with a presentation whose local component at `v` is irreducible, admissible
and equivalent to the local component of `P` at the place `w` above `v`, transported by an
entrywise topological isomorphism that agrees with the base change map followed by the
`w`-component of `finiteTensorMap v`. -/
theorem degreeOne_cuspidalDescent (h : Module.finrank F E = 1)
    (v : FinitePlace F) (w : FinitePlacesAbove E v) {r : ℕ}
    (T : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{uE, uW} T)
    (hT : HasUnitaryCentralCharacter T) (hP : (P.localComponent w.1).IsIrreducible) :
    ∃ (S : CuspidalOperatorRealization F r) (D : CuspidalSpectralPresentation.{uF, uV} S),
      HasUnitaryCentralCharacter S ∧
      CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW}
        T.isoClass S.isoClass ∧
      (D.localComponent v).IsIrreducible ∧ (D.localComponent v).IsAdmissible ∧
      ∃ a : FiniteLocalGL F (r + 1) v ≃ₜ* FiniteLocalGL E (r + 1) w.1,
        (∀ g, Matrix.GeneralLinearGroup.map
            ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
              (finiteTensorMap v).toRingHom)
            (BaseChange.baseChange (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) (r + 1) g) =
          a g) ∧
        Nonempty ((D.localComponent v).representation.Equiv
          ((P.localComponent w.1).representation.comp a.toMonoidHom)) := by
  let e : F ≃+* E :=
    RingEquiv.ofBijective (algebraMap F E) (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h)
  have he : ∀ x, e x = algebraMap F E x := fun _ => rfl
  obtain ⟨D, hD⟩ := (T.arithmeticComap e).exists_presentation_irreducible_admissible.{uF, uV}
  exact ⟨T.arithmeticComap e, D, arithmeticComapUnitaryCentralCharacter F E e r T hT,
    Unramified.CyclicStableDescentReduction.isWeakBaseChangeOf_arithmeticComap_of_finrank_eq_one
      Unramified.cuspidalSpectralAttachmentExistence.{uE, uV}
      Unramified.cuspidalSpectralAttachmentExistence.{uE, uW}
      Unramified.cuspidalSpectralArithmeticComap.{uF, uE, uV} h e he T,
    (hD v).1, (hD v).2, degreeOne_localComponent_equiv e he v w T P D (hD v).1 hP⟩

end DegreeOne

/-- **Global degree-one descent with its local component** (statement). Let `E/F` be an
extension of number fields of degree one, both adele quotients being compact, `v` a finite
place of `F` and `w` a place of `E` above `v`. Let `T` be a cuspidal operator realization of
`GL_{r+1}` over `E` with unitary central character and `P` a spectral presentation of `T`
whose local component at `w` is irreducible. Then there are a cuspidal operator realization
`S` of `GL_{r+1}` over `F` with unitary central character, the class of `T` being a weak base
change of the class of `S`, and a spectral presentation `D` of `S` whose local component at `v`
is irreducible and admissible, together with a topological group isomorphism
`a : GL_{r+1}(F_v) ≃ GL_{r+1}(E_w)` such that `a` is the base change map
`GL_{r+1}(F_v) → GL_{r+1}(F_v ⊗_F E)` followed by the `w`-component of `finiteTensorMap v`,
and the local component of `D` at `v` is equivalent to the local component of `P` at `w`
composed with `a`. -/
def DegreeOneCuspidalDescentStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)],
    Module.finrank F E = 1 →
    ∀ (v : FinitePlace F) (w : FinitePlacesAbove E v) (r : ℕ)
      (T : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{uE, uW} T),
      HasUnitaryCentralCharacter T → (P.localComponent w.1).IsIrreducible →
    ∃ (S : CuspidalOperatorRealization F r) (D : CuspidalSpectralPresentation.{uF, uV} S),
      HasUnitaryCentralCharacter S ∧
      CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW}
        T.isoClass S.isoClass ∧
      (D.localComponent v).IsIrreducible ∧ (D.localComponent v).IsAdmissible ∧
      ∃ a : FiniteLocalGL F (r + 1) v ≃ₜ* FiniteLocalGL E (r + 1) w.1,
        (∀ g, Matrix.GeneralLinearGroup.map
            ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
              (finiteTensorMap v).toRingHom)
            (BaseChange.baseChange (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) (r + 1) g) =
          a g) ∧
        Nonempty ((D.localComponent v).representation.Equiv
          ((P.localComponent w.1).representation.comp a.toMonoidHom))

/-- Proof of `DegreeOneCuspidalDescentStatement`. -/
theorem degreeOneCuspidalDescent : DegreeOneCuspidalDescentStatement.{uF, uE, uV, uW} :=
  fun _ _ _ _ _ _ _ _ _ h v w _ T P hT hP => degreeOne_cuspidalDescent h v w T P hT hP


end Langlands.Automorphic
