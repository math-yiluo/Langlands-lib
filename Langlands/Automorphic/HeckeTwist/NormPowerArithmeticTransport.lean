import Langlands.Automorphic.HeckeTwist.OperatorTwist
import Langlands.Automorphic.HeckeTwist.DifferentialMultiplier
import Langlands.Automorphic.ArithmeticTransportRelation
import Langlands.Automorphic.RealPlaceParameterNormPowerTwist
import Langlands.Global.ArchimedeanDifferentialTransport
import Langlands.Global.IdeleNormAbsoluteValue
import Langlands.Global.HeckeNormPower
import Langlands.Global.AdelicGLTransport
import Langlands.Global.Factors.CuspidalUnitaryNormPowerTwist

/-!
# Arithmetic transport of norm-power twists

Arithmetic transport of automorphic realizations along a field isomorphism `e : K ≃ L`
commutes with twisting by a complex power of the idelic norm composed with the determinant
(`OperatorRealization.IsArithmeticTransport.heckeDeterminantTwist_normPower`). In particular
the twist of a cuspidal realization with `σ`-stable class by `‖det‖^s` again has `σ`-stable
class (`CuspidalOperatorRealization.isGaloisStable_heckeDeterminantTwist_normPower`).
`CuspidalGaloisStableSplitCentreTwistStatement`, proved by
`cuspidalGaloisStableSplitCentreTwist`, combines this with the unitary twist to the split
centre. See the paired Markdown.
-/

noncomputable section

universe uK uL

open scoped NNReal

set_option autoImplicit false

namespace Langlands.Global

open NumberField AdelicFunctoriality

variable {K : Type uK} {L : Type uL} [Field K] [NumberField K] [Field L] [NumberField L]

/-- Arithmetic transport of infinite adeles carries the positive real scalar `t` to itself. -/
theorem infiniteAdeleEquiv_infiniteRealEmbedding (e : K ≃+* L) (t : ℝ) :
    infiniteAdeleEquiv e (PositiveRealIdeles.infiniteRealEmbedding K t) =
      PositiveRealIdeles.infiniteRealEmbedding L t := by
  have h := Rat.denseRange_cast.equalizer
    ((continuous_infiniteAdeleEquiv e).comp
      (PositiveRealIdeles.continuous_infiniteRealEmbedding K))
    (PositiveRealIdeles.continuous_infiniteRealEmbedding L) (by
      funext q
      change infiniteAdeleEquiv e (PositiveRealIdeles.infiniteRealEmbedding K (q : ℝ)) =
        PositiveRealIdeles.infiniteRealEmbedding L (q : ℝ)
      rw [AdelicFunctoriality.infiniteRealEmbedding_ratCast,
        AdelicFunctoriality.infiniteRealEmbedding_ratCast, infiniteAdeleEquiv_diagonal,
        map_ratCast])
  exact congrFun h t

/-- Arithmetic transport of ideles fixes the positive real ideles. -/
theorem ideleEquiv_positiveRealIdeles_full (e : K ≃+* L) (a : ℝ≥0ˣ) :
    ideleEquiv e (PositiveRealIdeles.full K a) = PositiveRealIdeles.full L a := by
  apply Units.ext
  apply Prod.ext
  · exact infiniteAdeleEquiv_infiniteRealEmbedding e ((a : ℝ≥0) : ℝ)
  · exact map_one (finiteAdeleEquiv e)

/-- Arithmetic transport of ideles preserves the normalized idelic absolute value. -/
theorem IdeleAbsoluteValue.full_ideleEquiv (e : K ≃+* L) (x : Ideles K) :
    IdeleAbsoluteValue.full L (ideleEquiv e x) = IdeleAbsoluteValue.full K x := by
  have hdim : Module.finrank ℚ L = Module.finrank ℚ K :=
    e.toRatAlgEquiv.toLinearEquiv.finrank_eq.symm
  let ι : Ideles K →ₜ* Ideles L :=
    { toMonoidHom := (ideleEquiv e).toMulEquiv.toMonoidHom
      continuous_toFun := (ideleEquiv e).continuous }
  have h : (IdeleAbsoluteValue.full L).comp ι = IdeleAbsoluteValue.full K := by
    apply IdeleAbsoluteValue.eq_of_positiveRealIdeles
    · intro a
      change IdeleAbsoluteValue.full L (ideleEquiv e (diagonalUnits K a)) = 1
      rw [ideleEquiv_diagonal]
      exact IdeleAbsoluteValue.full_diagonalUnits L _
    · intro a
      change IdeleAbsoluteValue.full L (ideleEquiv e (PositiveRealIdeles.full K a)) = _
      rw [ideleEquiv_positiveRealIdeles_full, PositiveRealIdeles.absoluteValue_full,
        PositiveRealIdeles.absoluteValue_full, hdim]
  exact DFunLike.congr_fun h x

/-- Norm powers are invariant under arithmetic transport of ideles. -/
theorem normPower_onIdeles_ideleEquiv (s : ℂ) (e : K ≃+* L) (x : Ideles K) :
    (HeckeCharacter.normPower L s).onIdeles (ideleEquiv e x) =
      (HeckeCharacter.normPower K s).onIdeles x := by
  apply Units.ext
  change (HeckeCharacter.normPower L s (ideleClassMap L (ideleEquiv e x)) : ℂ) =
    (HeckeCharacter.normPower K s (ideleClassMap K x) : ℂ)
  rw [HeckeCharacter.normPower_apply, HeckeCharacter.normPower_apply,
    IdeleAbsoluteValue.ideleClass_class, IdeleAbsoluteValue.ideleClass_class,
    IdeleAbsoluteValue.full_ideleEquiv]

/-- `‖det‖^s` is invariant under arithmetic transport of adelic matrices. -/
theorem normPower_adelicDeterminant_adelicEquiv (s : ℂ) (e : K ≃+* L) (n : ℕ)
    (g : AdelicGL K n) :
    (HeckeCharacter.normPower L s).adelicDeterminant n (AdelicGLTransport.adelicEquiv n e g) =
      (HeckeCharacter.normPower K s).adelicDeterminant n g := by
  change (HeckeCharacter.normPower L s).onIdeles
      (AdelicGL.determinant L n (AdelicGLTransport.adelicEquiv n e g)) =
    (HeckeCharacter.normPower K s).onIdeles (AdelicGL.determinant K n g)
  rw [AdelicGLTransport.determinant_adelicEquiv, normPower_onIdeles_ideleEquiv]

/-! ## The archimedean determinant character and its differential -/

namespace ArchimedeanDifferentialTransport

open ArchimedeanGL ArchimedeanGLTransport ArchimedeanLieTransport

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ)

/-- `‖det‖^s` on the infinite adelic group is invariant under arithmetic transport. -/
theorem normPower_infiniteDeterminantCharacter_map (s : ℂ) (e : K ≃+* L)
    (g : InfiniteAdelicGL K n) :
    (HeckeCharacter.normPower L s).infiniteDeterminantCharacter n
        (Matrix.GeneralLinearGroup.map (infiniteAdeleEquiv e).toRingHom g) =
      (HeckeCharacter.normPower K s).infiniteDeterminantCharacter n g := by
  rw [HeckeCharacter.infiniteDeterminantCharacter_apply,
    HeckeCharacter.infiniteDeterminantCharacter_apply,
    ← normPower_adelicDeterminant_adelicEquiv s e n, AdelicGLTransport.adelicEquiv_ofInfinite]
  rfl

/-- Arithmetic pullback carries the smooth function `‖det‖^s` to `‖det‖^s`. -/
theorem smoothComap_normPower_characterFunction (s : ℂ) (e : K ≃+* L) :
    smoothComap n e (characterFunction ((HeckeCharacter.normPower L s).infiniteDeterminantCharacter n)
        ((HeckeCharacter.normPower L s).infiniteDeterminantCharacter_mem_smoothFunctions n)) =
      characterFunction ((HeckeCharacter.normPower K s).infiniteDeterminantCharacter n)
        ((HeckeCharacter.normPower K s).infiniteDeterminantCharacter_mem_smoothFunctions n) := by
  apply Subtype.ext
  funext g
  change (((HeckeCharacter.normPower L s).infiniteDeterminantCharacter n
      (Matrix.GeneralLinearGroup.map (infiniteAdeleEquiv e).toRingHom g) : ℂˣ) : ℂ) =
    (((HeckeCharacter.normPower K s).infiniteDeterminantCharacter n g : ℂˣ) : ℂ)
  rw [normPower_infiniteDeterminantCharacter_map]

/-- The differential of `‖det‖^s` is invariant under the arithmetic real Lie transport. -/
theorem normPower_characterDifferential_realLieEquiv (s : ℂ) (e : K ≃+* L)
    (X : RealLieAlgebra K n) :
    characterDifferential ((HeckeCharacter.normPower L s).infiniteDeterminantCharacter n)
        ((HeckeCharacter.normPower L s).infiniteDeterminantCharacter_mem_smoothFunctions n)
        (realLieEquiv n e X) =
      characterDifferential ((HeckeCharacter.normPower K s).infiniteDeterminantCharacter n)
        ((HeckeCharacter.normPower K s).infiniteDeterminantCharacter_mem_smoothFunctions n) X := by
  have h := congrArg (fun f : SmoothFunctions K n => f.val 1)
    (smoothComap_smoothDifferential n e X
      (characterFunction ((HeckeCharacter.normPower L s).infiniteDeterminantCharacter n)
        ((HeckeCharacter.normPower L s).infiniteDeterminantCharacter_mem_smoothFunctions n)))
  simp only [smoothComap_normPower_characterFunction] at h
  change (smoothDifferential L n (realLieEquiv n e X) (characterFunction _ _)).val
      (Matrix.GeneralLinearGroup.map (infiniteAdeleEquiv e).toRingHom 1) = _ at h
  rw [map_one] at h
  exact h

/-- The complexified differential of `‖det‖^s` is invariant under the arithmetic complex Lie
transport. -/
theorem normPower_complexCharacterDifferential_complexLieEquiv (s : ℂ) (e : K ≃+* L)
    (U : ComplexLieAlgebra K n) :
    complexCharacterDifferential ((HeckeCharacter.normPower L s).infiniteDeterminantCharacter n)
        ((HeckeCharacter.normPower L s).infiniteDeterminantCharacter_mem_smoothFunctions n)
        (complexLieEquiv n e U) =
      complexCharacterDifferential ((HeckeCharacter.normPower K s).infiniteDeterminantCharacter n)
        ((HeckeCharacter.normPower K s).infiniteDeterminantCharacter_mem_smoothFunctions n) U := by
  induction U using TensorProduct.inductionOn with
  | tmul z X =>
    rw [complexLieEquiv_tmul, complexCharacterDifferential_tmul,
      complexCharacterDifferential_tmul, normPower_characterDifferential_realLieEquiv]
  | add U V hU hV => simp only [map_add, hU, hV]

/-- The enveloping shift of `‖det‖^s` commutes with the arithmetic enveloping transport. -/
theorem heckeEnvelopingShift_normPower_envelopingEquiv (s : ℂ) (e : K ≃+* L)
    (a : EnvelopingAlgebra K n) :
    Automorphic.heckeEnvelopingShift n (HeckeCharacter.normPower L s) (envelopingEquiv n e a) =
      envelopingEquiv n e (Automorphic.heckeEnvelopingShift n (HeckeCharacter.normPower K s) a) := by
  have h : (Automorphic.heckeEnvelopingShift n (HeckeCharacter.normPower L s)).comp
      (envelopingEquiv n e).toAlgHom =
      (envelopingEquiv n e).toAlgHom.comp
        (Automorphic.heckeEnvelopingShift n (HeckeCharacter.normPower K s)) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro U
    change Automorphic.heckeEnvelopingShift n (HeckeCharacter.normPower L s)
        (envelopingEquiv n e (envelopingGenerator K n U)) =
      envelopingEquiv n e (Automorphic.heckeEnvelopingShift n (HeckeCharacter.normPower K s)
        (envelopingGenerator K n U))
    simp only [Automorphic.heckeEnvelopingShift, characterShift, envelopingEquiv_generator,
      envelopingShift_generator, map_add, AlgEquiv.commutes,
      normPower_complexCharacterDifferential_complexLieEquiv]
  exact AlgHom.congr_fun h a

end ArchimedeanDifferentialTransport

end Langlands.Global

namespace Langlands.Automorphic

open Langlands.Global

variable {K : Type uK} {L : Type uL} [Field K] [NumberField K] [Field L] [NumberField L] {n : ℕ}

namespace OperatorRealization

omit [NumberField K] [NumberField L] in
/-- Conjugating an intertwining linear equivalence by two identifications that multiply the
actions by the same scalar gives an intertwining linear equivalence. -/
theorem conj_apply_eq_of_smul {V W V' W' : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] [AddCommMonoid V'] [Module ℂ V'] [AddCommMonoid W']
    [Module ℂ W'] (twS : V ≃ₗ[ℂ] V') (twT : W ≃ₗ[ℂ] W') (φ : V ≃ₗ[ℂ] W)
    {ρS : V → V} {ρT : W → W} {ρS' : V' → V'} {ρT' : W' → W'} (c : ℂ)
    (hS : ∀ x, ρS' (twS x) = c • twS (ρS x)) (hT : ∀ y, ρT' (twT y) = c • twT (ρT y))
    (hφ : ∀ x, φ (ρS x) = ρT (φ x)) (f' : V') :
    ((twS.symm.trans φ).trans twT) (ρS' f') = ρT' (((twS.symm.trans φ).trans twT) f') := by
  obtain ⟨x, rfl⟩ := twS.surjective f'
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hS, map_smul, hφ, hT]

/-- The transport equations pass to the twists by `‖det‖^s` on both sides, for the linear
equivalence obtained by conjugating with the twist identifications. -/
theorem ArithmeticTransportEquations.heckeDeterminantTwist_normPower {e : K ≃+* L}
    {S : OperatorRealization K n} {T : OperatorRealization L n} {φ : S.Space ≃ₗ[ℂ] T.Space}
    (h : ArithmeticTransportEquations e S T φ) (s : ℂ) :
    ArithmeticTransportEquations e (S.heckeDeterminantTwist (HeckeCharacter.normPower K s))
      (T.heckeDeterminantTwist (HeckeCharacter.normPower L s))
      (((S.heckeDeterminantTwistEquiv (HeckeCharacter.normPower K s)).toLinearEquiv.symm.trans
        φ).trans (T.heckeDeterminantTwistEquiv (HeckeCharacter.normPower L s)).toLinearEquiv) := by
  obtain ⟨hf, hk, ha⟩ := h
  refine ⟨fun d f' => ?_, fun k f' => ?_, fun a f' => ?_⟩
  · have hc : ((HeckeCharacter.normPower L s).adelicDeterminant n
        (AdelicGL.ofFinite L n (AdelicGLTransport.finiteEquiv n e d)) : ℂ) =
        ((HeckeCharacter.normPower K s).adelicDeterminant n (AdelicGL.ofFinite K n d) : ℂ) := by
      rw [← AdelicGLTransport.adelicEquiv_ofFinite, normPower_adelicDeterminant_adelicEquiv]
    exact conj_apply_eq_of_smul _ _ φ _
      (fun x => S.heckeDeterminantTwistEquiv_finite (HeckeCharacter.normPower K s) d x)
      (fun y => (T.heckeDeterminantTwistEquiv_finite (HeckeCharacter.normPower L s)
        (AdelicGLTransport.finiteEquiv n e d) y).trans (congrArg (· • _) hc))
      (hf d) f'
  · have hK : ((HeckeCharacter.normPower K s).adelicDeterminant n
        (AdelicGL.ofInfinite K n k.val) : ℂ) = 1 := by
      rw [RealPlaceNormPowerTwist.normPower_adelicDeterminant_compact, Units.val_one]
    have hL : ((HeckeCharacter.normPower L s).adelicDeterminant n
        (AdelicGL.ofInfinite L n (ArchimedeanCompactTransport.compactEquiv n e k).val) : ℂ) = 1 := by
      rw [RealPlaceNormPowerTwist.normPower_adelicDeterminant_compact, Units.val_one]
    exact conj_apply_eq_of_smul _ _ φ 1
      (fun x => (S.heckeDeterminantTwistEquiv_compact (HeckeCharacter.normPower K s) k x).trans
        (congrArg (· • _) hK))
      (fun y => (T.heckeDeterminantTwistEquiv_compact (HeckeCharacter.normPower L s)
        (ArchimedeanCompactTransport.compactEquiv n e k) y).trans (congrArg (· • _) hL))
      (hk k) f'
  · exact conj_apply_eq_of_smul _ _ φ 1
      (fun x => (S.heckeDeterminantTwistEquiv_differential (HeckeCharacter.normPower K s) a x).trans
        (one_smul ℂ _).symm)
      (fun y => ((T.heckeDeterminantTwistEquiv_differential (HeckeCharacter.normPower L s)
        (ArchimedeanLieTransport.envelopingEquiv n e a) y).trans
          (congrArg (fun b => T.heckeDeterminantTwistEquiv (HeckeCharacter.normPower L s)
            (T.envelopingAction b y))
            (ArchimedeanDifferentialTransport.heckeEnvelopingShift_normPower_envelopingEquiv
              n s e a))).trans (one_smul ℂ _).symm)
      (fun x => ha _ x) f'

/-- Arithmetic transport commutes with twisting both sides by `‖det‖^s`. -/
theorem IsArithmeticTransport.heckeDeterminantTwist_normPower {e : K ≃+* L}
    {S : OperatorRealization K n} {T : OperatorRealization L n}
    (h : IsArithmeticTransport e S T) (s : ℂ) :
    IsArithmeticTransport e (S.heckeDeterminantTwist (HeckeCharacter.normPower K s))
      (T.heckeDeterminantTwist (HeckeCharacter.normPower L s)) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨_, hφ.heckeDeterminantTwist_normPower s⟩

end OperatorRealization

namespace CuspidalOperatorRealization

variable [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)] {r : ℕ}

/-- Arithmetic transport of cuspidal realizations commutes with twisting by `‖det‖^s`. -/
theorem IsArithmeticTransport.heckeDeterminantTwist_normPower {e : K ≃+* L}
    {S : CuspidalOperatorRealization K r} {T : CuspidalOperatorRealization L r}
    (h : IsArithmeticTransport e S T) (s : ℂ) :
    IsArithmeticTransport e (S.heckeDeterminantTwist (HeckeCharacter.normPower K s))
      (T.heckeDeterminantTwist (HeckeCharacter.normPower L s)) :=
  OperatorRealization.IsArithmeticTransport.heckeDeterminantTwist_normPower h s

/-- **Galois stability of norm-power twists.** If the class of `T` is stable under a field
automorphism `σ`, so is the class of its twist by `‖det‖^s`. -/
theorem isGaloisStable_heckeDeterminantTwist_normPower {F : Type*} [Field F] [Algebra F L]
    {σ : L ≃ₐ[F] L} {T : CuspidalOperatorRealization L r} (h : T.isoClass.IsGaloisStable σ)
    (s : ℂ) :
    (T.heckeDeterminantTwist (HeckeCharacter.normPower L s)).isoClass.IsGaloisStable σ :=
  (IsoClass.isArithmeticTransport_isoClass_iff _ _ _).mpr
    (((IsoClass.isArithmeticTransport_isoClass_iff _ _ _).mp h).heckeDeterminantTwist_normPower s)

end CuspidalOperatorRealization

universe uF uE

open ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter) in
/-- **Normalization to the split centre preserving Galois stability.** Let `E` be a number
field with compact adele quotient, `σ` an automorphism of `E` over a field `F`, and `T` a
cuspidal operator realization of `GL_(r+1)` over `E` with unitary central character and
`σ`-stable class. Then there is a real `t` such that `‖·‖^(t i)` is unitary, and the twist of
`T` by `‖det‖^(t i)` is trivial on the split centre and has `σ`-stable class. -/
def CuspidalGaloisStableSplitCentreTwistStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [Field E] [NumberField E] [Algebra F E]
    [CompactSpace (AdeleQuotient E)] (σ : E ≃ₐ[F] E) (r : ℕ)
    (T : CuspidalOperatorRealization E r),
    HasUnitaryCentralCharacter T → T.isoClass.IsGaloisStable σ →
    ∃ t : ℝ, (∀ a, ‖(HeckeCharacter.normPower E ((t : ℂ) * Complex.I) a : ℂ)‖ = 1) ∧
      CuspidalPairPoles.IsTrivialOnSplitCentre
        (T.heckeDeterminantTwist (HeckeCharacter.normPower E ((t : ℂ) * Complex.I))) ∧
      (T.heckeDeterminantTwist
        (HeckeCharacter.normPower E ((t : ℂ) * Complex.I))).isoClass.IsGaloisStable σ

/-- Proof of `CuspidalGaloisStableSplitCentreTwistStatement`. -/
theorem cuspidalGaloisStableSplitCentreTwist :
    CuspidalGaloisStableSplitCentreTwistStatement.{uF, uE} := by
  intro F E _ _ _ _ _ σ r T hT hst
  obtain ⟨t, hu, hs⟩ := cuspidalUnitaryNormPowerTwist E r T hT
  exact ⟨t, hu, hs,
    CuspidalOperatorRealization.isGaloisStable_heckeDeterminantTwist_normPower hst _⟩

end Langlands.Automorphic
