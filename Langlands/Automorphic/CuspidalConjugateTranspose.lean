import Langlands.Automorphic.ContragredientUniqueness
import Langlands.Automorphic.Unramified.WeakBaseChangeConjugateDual
import Langlands.Global.RankinSelberg.CuspidalArchimedeanModelPairingReduction
import Langlands.Representation.Archimedean.ComplexTransposePairingProof

/-! # Conjugate transpose on a totally complex cuspidal source -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open NumberField IsDedekindDomain Langlands.Global Langlands.Global.CMConjugation
open Langlands.Automorphic ArchimedeanGL

namespace Langlands.Automorphic.CuspidalOperatorRealization

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [CompactSpace (AdeleQuotient F)] {r : ℕ}

private local instance {n : ℕ} : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} : AddCommGroup (StableAutomorphicFunctions F n) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

variable (F) in
/-- Inverse transpose followed by CM conjugation on the archimedean group. -/
def infiniteConjugateTranspose (n : ℕ) : InfiniteAdelicGL F n ≃ₜ* InfiniteAdelicGL F n :=
  (GeneralLinear.inverseTransposeContinuous n (InfiniteAdeleRing F)).trans (infiniteConj F n)

variable (F) in
/-- Inverse transpose followed by CM conjugation on the finite adelic group. -/
def finiteConjugateTranspose (n : ℕ) : FiniteAdelicGL F n ≃* FiniteAdelicGL F n :=
  (GeneralLinear.inverseTranspose n _).trans (finiteConj F n).toMulEquiv

variable (F) in
/-- The conjugate inverse transpose on the standard compact subgroup. -/
def compactConjugateTranspose (n : ℕ) :
    standardInfiniteCompact F n →* standardInfiniteCompact F n :=
  (compactConj F n).comp (compactTranspose F n).toMonoidHom

variable (F) in
/-- The conjugate inverse transpose on the universal enveloping algebra. -/
def envelopingConjugateTranspose (n : ℕ) :
    EnvelopingAlgebra F n ≃ₐ[ℂ] EnvelopingAlgebra F n :=
  (envelopingIota F n).trans (ArchimedeanLieTransport.envelopingEquiv n (fieldConj F))

attribute [local instance 100] LieRing.ofAssociativeRing

omit [IsCMField F] in
/-- In the totally complex case only the complex local inverse-transpose
pairing is used to assemble the cuspidal contragredient pairing. -/
private theorem transpose_isContragredientOf (S : CuspidalOperatorRealization F r) :
    S.transpose.realization.IsContragredientOf S.realization := by
  let A := S.finiteInfiniteDecomposition
  let P := S.placeDensityModels
  let C := FiniteAdelicGL.TransposePairing.pairing r A.finite.toSubmodule
    A.finite.toRepresentation A.admissible A.irreducible
  let B := P.fullTransposePairing A.finite S.irreducible A.nonzero
    A.irreducible A.admissible C.val C.property.1 C.property.2
    (fun v => absurd v.2 (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
      (NumberField.IsTotallyComplex.isComplex v.1)))
    (fun v => Langlands.Archimedean.complexTransposePairing r _
      (P.sourceCompact (.inr v)) (P.sourceLie (.inr v))
      (P.source_isComplexGKModule v) (P.densityHyp (.inr v)).irreducible
      (P.densityHyp (.inr v)).admissible)
  exact Langlands.Global.RankinSelbergGlobal.cuspidalTranspose_isContragredientOf_of_nonzero
    S B.property.1 B.property.2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
/-- A conjugate self-dual cuspidal realization over a totally complex field has
a linear equivalence that intertwines the three twisted operator actions. -/
theorem exists_conjugateTransposeEquiv (S : CuspidalOperatorRealization F r)
    (hS : S.isoClass.IsConjugateSelfDual) :
    ∃ J : S.Space ≃ₗ[ℂ] S.Space,
      (∀ (d : FiniteAdelicGL F (r + 1)) (v : S.Space), J (S.realization.finiteRepresentation d v) =
        S.realization.finiteRepresentation (finiteConjugateTranspose F (r + 1) d) (J v)) ∧
      (∀ (k : standardInfiniteCompact F (r + 1)) (v : S.Space), J (S.realization.compactRepresentation k v) =
        S.realization.compactRepresentation (compactConjugateTranspose F (r + 1) k) (J v)) ∧
      (∀ (a : EnvelopingAlgebra F (r + 1)) (v : S.Space), J (S.realization.envelopingAction a v) =
        S.realization.envelopingAction (envelopingConjugateTranspose F (r + 1) a) (J v)) := by
  let T := S.realization
  have hC := T.complexConj_isContragredientOf_of_isConjugateSelfDual
    ((S.isoClass_isConjugateSelfDual_iff).mp hS)
  have hT : T.transpose.IsContragredientOf T := transpose_isContragredientOf S
  obtain ⟨e⟩ := hT.nonempty_equivalence hC
  let A := T.transposeEquiv
  let B := T.complexConjEquiv.toLinearEquiv
  let J := A.trans (e.toLinearEquiv.trans B.symm)
  have hJ (v : S.Space) : B (J v) = e (A v) := B.apply_symm_apply _
  refine ⟨J, ?_, ?_, ?_⟩
  · intro d v
    let d' := GeneralLinear.inverseTranspose (r + 1) (FiniteAdeleRing (𝓞 F) F) d
    have h₁ : T.transpose.finiteRepresentation d' (A v) = A (T.finiteRepresentation d v) := by
      simpa only [d', GeneralLinear.inverseTranspose_involutive] using T.transposeEquiv_finite d' v
    have h₂ := OperatorRealization.Intertwiner.finite e.toIntertwiningMap d' (A v)
    change e (T.transpose.finiteRepresentation d' (A v)) =
      T.complexConj.finiteRepresentation d' (e (A v)) at h₂
    have h₃ := T.complexConjEquiv_finite d' (J v)
    change T.complexConj.finiteRepresentation d' (B (J v)) =
      B (T.finiteRepresentation (finiteConjugateTranspose F (r + 1) d) (J v)) at h₃
    rw [hJ] at h₃
    apply B.injective
    exact (hJ _).trans ((congrArg e h₁.symm).trans (h₂.trans h₃))
  · intro k v
    let k' := compactTranspose F (r + 1) k
    have h₁ : T.transpose.compactRepresentation k' (A v) = A (T.compactRepresentation k v) := by
      simpa only [k', compactTranspose_involutive] using T.transposeEquiv_compact k' v
    have h₂ := OperatorRealization.Intertwiner.compact e.toIntertwiningMap k' (A v)
    change e (T.transpose.compactRepresentation k' (A v)) =
      T.complexConj.compactRepresentation k' (e (A v)) at h₂
    have h₃ := T.complexConjEquiv_compact k' (J v)
    change T.complexConj.compactRepresentation k' (B (J v)) =
      B (T.compactRepresentation (compactConjugateTranspose F (r + 1) k) (J v)) at h₃
    rw [hJ] at h₃
    apply B.injective
    exact (hJ _).trans ((congrArg e h₁.symm).trans (h₂.trans h₃))
  · intro a v
    let a' := envelopingIota F (r + 1) a
    have h₁ : T.transpose.envelopingAction a' (A v) = A (T.envelopingAction a v) := by
      simpa only [a', envelopingIota_involutive] using T.transposeEquiv_differential a' v
    have h₂ := OperatorRealization.Intertwiner.differential e.toIntertwiningMap a' (A v)
    change e (T.transpose.envelopingAction a' (A v)) =
      T.complexConj.envelopingAction a' (e (A v)) at h₂
    have h₃ := T.complexConjEquiv_differential a' (J v)
    change T.complexConj.envelopingAction a' (B (J v)) =
      B (T.envelopingAction (envelopingConjugateTranspose F (r + 1) a) (J v)) at h₃
    rw [hJ] at h₃
    apply B.injective
    exact (hJ _).trans ((congrArg e h₁.symm).trans (h₂.trans h₃))

omit [IsTotallyComplex F] [CompactSpace (AdeleQuotient F)] in
/-- On real Lie generators the enveloping involution applies inverse transpose
on the Lie algebra followed by the CM action. -/
theorem envelopingConjugateTranspose_generator (X : RealLieAlgebra F (r + 1)) :
    envelopingConjugateTranspose F (r + 1) (envelopingGenerator F (r + 1) (complexify F (r + 1) X)) =
      envelopingGenerator F (r + 1) (complexify F (r + 1)
        (ArchimedeanLieTransport.realLieEquiv (r + 1) (fieldConj F) (realLieIota F (r + 1) X))) := by
  rw [envelopingConjugateTranspose, AlgEquiv.trans_apply, envelopingIota_generator,
    show complexLieIota F (r + 1) (complexify F (r + 1) X) =
      complexify F (r + 1) (realLieIota F (r + 1) X) from rfl,
    ArchimedeanLieTransport.envelopingEquiv_generator,
    ArchimedeanLieTransport.complexLieEquiv_complexify]

end Langlands.Automorphic.CuspidalOperatorRealization
