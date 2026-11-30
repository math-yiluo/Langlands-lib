import Langlands.Automorphic.Unramified.CuspidalDeterminantTwistArithmeticComapProof
import Langlands.Automorphic.HeckeTwist.OperatorTwist
import Langlands.Global.ArchimedeanDifferentialTransport

/-!
# Hecke determinant twists under arithmetic transport

For an isomorphism of number fields `e : K ≃+* L` and a Hecke character `χ` of `L`, arithmetic
transport along `e` carries the twist `T ⊗ (χ ∘ det)` of an operator realization over `L` to
the twist by the pulled-back character `HeckeCharacter.comap e χ`:
`OperatorRealization.IsArithmeticTransport.heckeDeterminantTwist`. No finiteness of the order of
`χ` is assumed, so the archimedean component of `χ` may be nontrivial on the identity
component; the enveloping algebra actions are then shifted by the derivative of the
archimedean determinant character (`heckeEnvelopingShift`), and these shifts are compatible with
the arithmetic transport of enveloping algebras (`envelopingEquiv_heckeEnvelopingShift`).

For a Galois automorphism `σ` and a σ-invariant Hecke character `η` (`comap σ η = η`), the twist
of a σ-stable cuspidal class by `η` is σ-stable:
`CuspidalOperatorRealization.isGaloisStable_heckeDeterminantTwist`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Automorphic

open Langlands.Global Langlands.Global.AdelicFunctoriality

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] {n : ℕ}

local instance heckeTransportTwistRationalGroup {F : Type*} [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance heckeTransportTwistContinuousGroup {F : Type*} [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance heckeTransportTwistFiniteSmoothGroup {F : Type*} [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance heckeTransportTwistFormGroup {F : Type*} [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance heckeTransportTwistStableGroup {F : Type*} [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (StableAutomorphicFunctions F n) :=
  Submodule.addCommGroup _
local instance heckeTransportTwistSpaceGroup {F : Type*} [Field F] [NumberField F]
    (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

/-- The archimedean determinant character of the pulled-back Hecke character is the original
one composed with the arithmetic transport of the infinite adelic group. -/
theorem infiniteDeterminantCharacter_comap (e : K ≃+* L) (χ : HeckeCharacter L)
    (g : InfiniteAdelicGL K n) :
    (HeckeCharacter.comap e χ).infiniteDeterminantCharacter n g =
      χ.infiniteDeterminantCharacter n (AdelicGLTransport.infiniteEquiv n e g) := by
  apply Units.ext
  have h := determinantTwistScalar_comap (n := n) e χ (AdelicGL.ofInfinite K n g)
  rw [AdelicGLTransport.adelicEquiv_ofInfinite] at h
  exact h

theorem infiniteEquiv_eq_map (e : K ≃+* L) (g : InfiniteAdelicGL K n) :
    AdelicGLTransport.infiniteEquiv n e g =
      Matrix.GeneralLinearGroup.map (infiniteAdeleEquiv e).toRingHom g :=
  Units.ext (Matrix.ext fun _ _ => rfl)

/-- The arithmetic pullback of the archimedean determinant character of `χ`, as a smooth
function, is the archimedean determinant character of `comap e χ`. -/
theorem smoothComap_characterFunction_infiniteDeterminantCharacter (e : K ≃+* L)
    (χ : HeckeCharacter L) :
    ArchimedeanGLTransport.smoothComap n e
        (ArchimedeanGL.characterFunction (χ.infiniteDeterminantCharacter n)
          (χ.infiniteDeterminantCharacter_mem_smoothFunctions n)) =
      ArchimedeanGL.characterFunction ((HeckeCharacter.comap e χ).infiniteDeterminantCharacter n)
        ((HeckeCharacter.comap e χ).infiniteDeterminantCharacter_mem_smoothFunctions n) := by
  apply Subtype.ext
  funext g
  change ((χ.infiniteDeterminantCharacter n
      (Matrix.GeneralLinearGroup.map (infiniteAdeleEquiv e).toRingHom g) : ℂˣ) : ℂ) =
    (((HeckeCharacter.comap e χ).infiniteDeterminantCharacter n g : ℂˣ) : ℂ)
  rw [infiniteDeterminantCharacter_comap, infiniteEquiv_eq_map]

/-- The derivatives at the identity of the two archimedean determinant characters correspond
under the arithmetic transport of real Lie algebras. -/
theorem characterDifferential_comap (e : K ≃+* L) (χ : HeckeCharacter L)
    (X : ArchimedeanGL.RealLieAlgebra K n) :
    ArchimedeanGL.characterDifferential (χ.infiniteDeterminantCharacter n)
        (χ.infiniteDeterminantCharacter_mem_smoothFunctions n)
        (ArchimedeanLieTransport.realLieEquiv n e X) =
      ArchimedeanGL.characterDifferential
        ((HeckeCharacter.comap e χ).infiniteDeterminantCharacter n)
        ((HeckeCharacter.comap e χ).infiniteDeterminantCharacter_mem_smoothFunctions n) X := by
  have h := ArchimedeanDifferentialTransport.smoothComap_smoothDifferential n e X
    (ArchimedeanGL.characterFunction (χ.infiniteDeterminantCharacter n)
      (χ.infiniteDeterminantCharacter_mem_smoothFunctions n))
  rw [ArchimedeanGL.smoothDifferential_characterFunction, map_smul,
    smoothComap_characterFunction_infiniteDeterminantCharacter,
    ArchimedeanGL.smoothDifferential_characterFunction] at h
  have h1 := congrArg (fun f : ArchimedeanGL.SmoothFunctions K n => f.val 1) h
  simp only [SetLike.val_smul, Pi.smul_apply, ArchimedeanGL.characterFunction_apply, map_one,
    Units.val_one, smul_eq_mul, mul_one] at h1
  exact h1

/-- The complex-linear derivatives correspond under the arithmetic transport of complexified
Lie algebras. -/
theorem complexCharacterDifferential_comap (e : K ≃+* L) (χ : HeckeCharacter L)
    (U : ArchimedeanGL.ComplexLieAlgebra K n) :
    ArchimedeanGL.complexCharacterDifferential (χ.infiniteDeterminantCharacter n)
        (χ.infiniteDeterminantCharacter_mem_smoothFunctions n)
        (ArchimedeanLieTransport.complexLieEquiv n e U) =
      ArchimedeanGL.complexCharacterDifferential
        ((HeckeCharacter.comap e χ).infiniteDeterminantCharacter n)
        ((HeckeCharacter.comap e χ).infiniteDeterminantCharacter_mem_smoothFunctions n) U := by
  induction U using TensorProduct.inductionOn with
  | tmul z X =>
    rw [ArchimedeanLieTransport.complexLieEquiv_tmul,
      ArchimedeanGL.complexCharacterDifferential_tmul,
      ArchimedeanGL.complexCharacterDifferential_tmul, characterDifferential_comap]
  | add U V hU hV => rw [map_add, map_add, map_add, hU, hV]

section Enveloping

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The arithmetic transport of enveloping algebras intertwines the Hecke shifts of `χ` and of
its pullback. -/
theorem envelopingEquiv_heckeEnvelopingShift (e : K ≃+* L) (χ : HeckeCharacter L)
    (a : ArchimedeanGL.EnvelopingAlgebra K n) :
    ArchimedeanLieTransport.envelopingEquiv n e
        (heckeEnvelopingShift n (HeckeCharacter.comap e χ) a) =
      heckeEnvelopingShift n χ (ArchimedeanLieTransport.envelopingEquiv n e a) := by
  have h : (ArchimedeanLieTransport.envelopingEquiv n e).toAlgHom.comp
        (heckeEnvelopingShift n (HeckeCharacter.comap e χ)) =
      (heckeEnvelopingShift n χ).comp (ArchimedeanLieTransport.envelopingEquiv n e).toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro U
    change ArchimedeanLieTransport.envelopingEquiv n e
        (heckeEnvelopingShift n (HeckeCharacter.comap e χ)
          (ArchimedeanGL.envelopingGenerator K n U)) =
      heckeEnvelopingShift n χ (ArchimedeanLieTransport.envelopingEquiv n e
        (ArchimedeanGL.envelopingGenerator K n U))
    simp only [heckeEnvelopingShift, ArchimedeanGL.characterShift,
      ArchimedeanGL.envelopingShift_generator, map_add, AlgEquiv.commutes,
      ArchimedeanLieTransport.envelopingEquiv_generator]
    rw [complexCharacterDifferential_comap]
  exact AlgHom.congr_fun h a

end Enveloping

/-- The scalar of the determinant twist is the value of the adelic determinant character. -/
theorem determinantTwistScalar_eq_adelicDeterminant (χ : HeckeCharacter K) (g : AdelicGL K n) :
    determinantTwistScalar χ g = (χ.adelicDeterminant n g : ℂ) := rfl

namespace OperatorRealization

/-- One scalar operator equation conjugated by a linear equivalence and two multiplication
isomorphisms. -/
theorem conjugate_twist_equation {V W V' W' : Type*} [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup V'] [AddCommGroup W'] [Module ℂ V] [Module ℂ W] [Module ℂ V'] [Module ℂ W']
    (φ : V ≃ₗ[ℂ] W) (qS : V ≃ₗ[ℂ] V') (qT : W ≃ₗ[ℂ] W') (A : Module.End ℂ V)
    (A' : Module.End ℂ V') (B : Module.End ℂ W) (B' : Module.End ℂ W') {c c' : ℂ}
    (hc : c' = c) (hqS : ∀ f, A' (qS f) = c' • qS (A f)) (hφ : ∀ f, φ (A f) = B (φ f))
    (hqT : ∀ g, B' (qT g) = c • qT (B g)) (x : V') :
    ((qS.symm.trans φ).trans qT) (A' x) = B' (((qS.symm.trans φ).trans qT) x) := by
  obtain ⟨f, rfl⟩ := qS.surjective x
  simp only [LinearEquiv.trans_apply, hqS, map_smul, LinearEquiv.symm_apply_apply, hφ, hqT, hc]

/-- **Arithmetic transport of Hecke determinant twists.** If `φ` transports `S` (over `K`) to
`T` (over `L`) along `e`, then the twists `S ⊗ (comap e χ ∘ det)` and `T ⊗ (χ ∘ det)` are
transported along `e` by the conjugate of `φ` by the two multiplication isomorphisms. -/
theorem IsArithmeticTransport.heckeDeterminantTwist (e : K ≃+* L)
    {S : OperatorRealization K n} {T : OperatorRealization L n}
    (h : IsArithmeticTransport e S T) (χ : HeckeCharacter L) :
    IsArithmeticTransport e (S.heckeDeterminantTwist (HeckeCharacter.comap e χ))
      (T.heckeDeterminantTwist χ) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨((S.heckeDeterminantTwistEquiv (HeckeCharacter.comap e χ)).toLinearEquiv.symm.trans
    φ).trans (T.heckeDeterminantTwistEquiv χ).toLinearEquiv, ?_, ?_, ?_⟩
  · intro d x
    have hc := determinantTwistScalar_comap_ofFinite (n := n) e χ d
    rw [determinantTwistScalar_eq_adelicDeterminant,
      determinantTwistScalar_eq_adelicDeterminant] at hc
    exact conjugate_twist_equation φ _ _ (S.finiteRepresentation d)
      ((S.heckeDeterminantTwist (HeckeCharacter.comap e χ)).finiteRepresentation d)
      (T.finiteRepresentation (AdelicGLTransport.finiteEquiv n e d))
      ((T.heckeDeterminantTwist χ).finiteRepresentation (AdelicGLTransport.finiteEquiv n e d))
      hc
      (fun f => S.heckeDeterminantTwistEquiv_finite (HeckeCharacter.comap e χ) d f) (hφ.1 d)
      (fun g => T.heckeDeterminantTwistEquiv_finite χ _ g) x
  · intro k x
    have hc := determinantTwistScalar_comap_ofInfinite (n := n) e χ k
    rw [determinantTwistScalar_eq_adelicDeterminant,
      determinantTwistScalar_eq_adelicDeterminant] at hc
    exact conjugate_twist_equation φ _ _ (S.compactRepresentation k)
      ((S.heckeDeterminantTwist (HeckeCharacter.comap e χ)).compactRepresentation k)
      (T.compactRepresentation (ArchimedeanCompactTransport.compactEquiv n e k))
      ((T.heckeDeterminantTwist χ).compactRepresentation
        (ArchimedeanCompactTransport.compactEquiv n e k))
      hc
      (fun f => S.heckeDeterminantTwistEquiv_compact (HeckeCharacter.comap e χ) k f) (hφ.2.1 k)
      (fun g => T.heckeDeterminantTwistEquiv_compact χ _ g) x
  · intro a x
    have hB : ∀ f, φ (S.envelopingAction (heckeEnvelopingShift n (HeckeCharacter.comap e χ) a) f) =
        T.envelopingAction (heckeEnvelopingShift n χ
          (ArchimedeanLieTransport.envelopingEquiv n e a)) (φ f) := by
      intro f
      exact (hφ.2.2 (heckeEnvelopingShift n (HeckeCharacter.comap e χ) a) f).trans
        (congrArg (fun b => T.envelopingAction b (φ f))
          (envelopingEquiv_heckeEnvelopingShift e χ a))
    exact conjugate_twist_equation φ _ _
      (S.envelopingAction (heckeEnvelopingShift n (HeckeCharacter.comap e χ) a))
      ((S.heckeDeterminantTwist (HeckeCharacter.comap e χ)).envelopingAction a)
      (T.envelopingAction (heckeEnvelopingShift n χ
        (ArchimedeanLieTransport.envelopingEquiv n e a)))
      ((T.heckeDeterminantTwist χ).envelopingAction
        (ArchimedeanLieTransport.envelopingEquiv n e a)) (c := 1) (c' := 1) rfl
      (fun f => (S.heckeDeterminantTwistEquiv_differential (HeckeCharacter.comap e χ) a f).trans
        (one_smul ℂ _).symm) hB
      (fun g => (T.heckeDeterminantTwistEquiv_differential χ _ g).trans (one_smul ℂ _).symm) x

end OperatorRealization

namespace CuspidalOperatorRealization

variable {F : Type*} [Field F] [Algebra F L] [CompactSpace (AdeleQuotient L)] {r : ℕ}

/-- **Galois stability of twists.** The twist of a σ-stable cuspidal class by a Hecke character
`η` with `comap σ η = η` is σ-stable. -/
theorem isGaloisStable_heckeDeterminantTwist (σ : L ≃ₐ[F] L)
    {T : CuspidalOperatorRealization L r} (hT : T.isoClass.IsGaloisStable σ)
    (η : HeckeCharacter L) (hη : HeckeCharacter.comap σ.toRingEquiv η = η) :
    (T.heckeDeterminantTwist η).isoClass.IsGaloisStable σ := by
  have h := OperatorRealization.IsArithmeticTransport.heckeDeterminantTwist σ.toRingEquiv hT η
  rw [hη] at h
  exact h

end CuspidalOperatorRealization

end Langlands.Automorphic
