import Langlands.Global.Factors.CuspidalInducedTensorSpecialization
import Langlands.Global.Factors.CuspidalBlockFiniteEvaluation
import Langlands.Global.AdelicBlockMultiplicityTensorSource
import Langlands.Global.AdelicBlockAnchorInjectivity
import Langlands.Global.AdelicEisensteinGenericInjectivityProof
import Langlands.Global.AdelicEisensteinContinuationProof

/-!
# Automorphy of the finite constituents of cuspidally induced representations

For cuspidal realizations `T i` of `GL_{m i + 1}` with spectral presentations `P i`, the
finite tensor of the normalized local block inductions, built with the presentation
references, embeds in the smooth sections of the block parabolic together with a nonzero
infinite operator carrier. Eisenstein specialization realizes a simple operator quotient
containing the prescribed finite tensor as an automorphic subquotient.
`cuspidalInducedConstituentAutomorphy` applies this construction using
`eisensteinMeromorphicContinuation`.
-/

noncomputable section

universe u uQ

open NumberField
open scoped TensorProduct

set_option autoImplicit false
-- The default linters run far longer than elaboration on the carriers of this file.
set_option linter.all false

namespace Langlands.Global.CuspidalInducedFiniteTensor

open Langlands.Automorphic
open AdelicBlockScalarSections AdelicFiniteInfiniteOperatorTensor FiniteAdelicGL
open CompletionPadic (padicField)
open Correspondence (AutomorphicObject IsSubquotientOf sphericalSubgroup)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

set_option maxHeartbeats 100000 in
private theorem nontrivial_of_isIrreducible {G W : Type*} [Monoid G] [AddCommGroup W]
    [Module ℂ W] {π : Representation ℂ G W} (hπ : π.IsIrreducible) : Nontrivial W := by
  have : IsSimpleModule (MonoidAlgebra ℂ G) π.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule π).mp hπ
  have : Nontrivial π.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) π.asModule
  exact π.asModuleEquiv.symm.toEquiv.nontrivial

set_option maxHeartbeats 100000 in
private theorem nontrivial_of_isSubquotientOf {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {π : Representation ℂ G W} (hsub : IsSubquotientOf ρ π)
    [Nontrivial W] : Nontrivial V := by
  obtain ⟨S, f, hf⟩ := hsub
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨s, rfl⟩ := hf w
  refine ⟨⟨(s : V), 0, fun hs => hw ?_⟩⟩
  have hs0 : s = 0 := Subtype.ext hs
  rw [hs0, map_zero]

variable {F : Type u} [Field F] [NumberField F]

/-- A finite representation tensored with a nonzero infinite operator carrier
embeds in the operator action `a`. -/
abbrev HasTensorSource {r : ℕ} {X Z : Type u} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Z] [Module ℂ Z] (ρ : Representation ℂ (FiniteAdelicGL F (r + 1)) X)
    (a : FreeOperatorAlgebra F (r + 1) →ₐ[ℂ] Module.End ℂ Z) : Prop :=
  ∃ (I : Type u) (_ : AddCommGroup I) (_ : Module ℂ I) (_ : Nontrivial I)
    (κ : Representation ℂ (standardInfiniteCompact F (r + 1)) I)
    (δ : ArchimedeanGL.EnvelopingAlgebra F (r + 1) →ₐ[ℂ] Module.End ℂ I)
    (j : Representation.IntertwiningMap (tensorOperatorAction F (r + 1) ρ κ δ).toMonoidHom
      a.toMonoidHom), Function.Injective j

set_option maxHeartbeats 200000 in
/-- Such an embedding transports along an equivalence of the finite factor. -/
theorem HasTensorSource.of_equiv {r : ℕ} {X Y Z : Type u} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    {ρ : Representation ℂ (FiniteAdelicGL F (r + 1)) X}
    {ρ' : Representation ℂ (FiniteAdelicGL F (r + 1)) Y} (e : ρ.Equiv ρ')
    {a : FreeOperatorAlgebra F (r + 1) →ₐ[ℂ] Module.End ℂ Z}
    (hsrc : HasTensorSource ρ a) : HasTensorSource ρ' a := by
  obtain ⟨I, iI, mI, nI, κ, δ, j, hj⟩ := hsrc
  refine ⟨I, iI, mI, nI, κ, δ,
    j.comp (tensorOperatorIntertwiner F (r + 1) κ δ e.symm.toIntertwiningMap), ?_⟩
  intro x y hxy
  exact (LinearEquiv.rTensor I e.symm.toLinearEquiv).injective (hj hxy)

/-- The embedding of `HasTensorSource`, provided the finite carrier is nonzero. -/
abbrev HasTensorSourceOfNontrivial {r : ℕ} {X Z : Type u} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Z] [Module ℂ Z] (ρ : Representation ℂ (FiniteAdelicGL F (r + 1)) X)
    (a : FreeOperatorAlgebra F (r + 1) →ₐ[ℂ] Module.End ℂ Z) : Prop :=
  Nontrivial X → HasTensorSource ρ a

set_option maxHeartbeats 200000 in
/-- `HasTensorSourceOfNontrivial` transports along an equivalence of the finite factor. -/
theorem HasTensorSourceOfNontrivial.of_equiv {r : ℕ} {X Y Z : Type u}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    {ρ : Representation ℂ (FiniteAdelicGL F (r + 1)) X}
    {ρ' : Representation ℂ (FiniteAdelicGL F (r + 1)) Y} (e : ρ.Equiv ρ')
    {a : FreeOperatorAlgebra F (r + 1) →ₐ[ℂ] Module.End ℂ Z}
    (hsrc : HasTensorSourceOfNontrivial ρ a) : HasTensorSourceOfNontrivial ρ' a := by
  intro hY
  have hX : Nontrivial X := e.toLinearEquiv.toEquiv.nontrivial
  exact HasTensorSource.of_equiv e (hsrc hX)

variable [CompactSpace (AdeleQuotient F)] {r k : ℕ} {m : Fin k → ℕ}

local instance reductionLocalTopology (v : FinitePlace F) (n : ℕ) :
    TopologicalSpace (GeneralLinear n (padicField v).Carrier) :=
  (padicField v).canonicalGeneralLinearTopology n

attribute [local instance] LocalRealization.localRealizationSpaceAddCommGroup
  CuspidalOperatorRealization.FiniteInfiniteDecomposition.cuspidalFiniteInfiniteFactorGroup

local instance reductionFiniteAddGroup {n : ℕ} (B : GeneralLinear.BlockShape n)
    (S : ∀ i : Fin B.length, OperatorRealization F (B.size i)) :
    AddCommGroup (FiniteSmoothRealizedSections F B S) :=
  Submodule.addCommGroup _

local instance reductionSmoothAddGroup {n : ℕ} (B : GeneralLinear.BlockShape n)
    (S : ∀ i : Fin B.length, OperatorRealization F (B.size i)) :
    AddCommGroup (smoothCompactFiniteSections F B S) :=
  Submodule.addCommGroup _

variable (hm : ∑ i, (m i + 1) = r + 1) {T : ∀ i, CuspidalOperatorRealization F (m i)}
  (P : ∀ i, CuspidalSpectralPresentation.{u, uQ} (T i))
  (h : ∀ i, HasIrreducibleAdmissibleComponents (P i))
  (A : ∀ v : FinitePlace F, AutomorphicObject.{u, u} (padicField v) r.succPNat)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

/-! Local instances avoid repeating expensive searches on the carriers built from
the presentations. -/

local instance presentationInducedGroup (v : FinitePlace F) :
    AddCommGroup (LocalBlockInduced F (CuspidalBlockInduction.blockShape hm) v
      (CuspidalBlockInduction.finiteBlockAction P v)) :=
  inferInstance

local instance presentationInducedModule (v : FinitePlace F) :
    Module ℂ (LocalBlockInduced F (CuspidalBlockInduction.blockShape hm) v
      (CuspidalBlockInduction.finiteBlockAction P v)) :=
  inferInstance

local instance finiteReferencesSourceGroup :
    AddCommGroup (CuspidalBlockInduction.finiteReferences hm P).Source :=
  inferInstance

local instance finiteReferencesSourceModule :
    Module ℂ (CuspidalBlockInduction.finiteReferences hm P).Source :=
  inferInstance

local notation "srcPres" => (CuspidalBlockInduction.finiteReferences hm P).sourceRepresentation
local notation "a₀" => blockSectionOperatorAction F r (CuspidalBlockInduction.blockShape hm)
  (fun i => (T i).realization) 0

section Evaluation

open GeneralLinear AdelicBlockParabolic AdelicBlockDeterminantCharacter

local notation "Bh" => CuspidalBlockInduction.blockShape hm

set_option maxHeartbeats 400000 in
/-- A faithful finite inducing evaluation of a smooth nonzero representation into the
finite factors of the cuspidal blocks gives a block tensor source. -/
theorem hasTensorSource_of_evaluationData {X : Type u} [AddCommGroup X] [Module ℂ X]
    [Nontrivial X] {ρ : Representation ℂ (FiniteAdelicGL F (r + 1)) X} (hρ : IsSmooth ρ)
    (ev : CuspidalBlockInduction.FiniteEvaluationData ρ
      (CuspidalBlockInduction.inducingFiniteLeviRepresentation hm T)
      (fun (p : AdelicBlockParabolic.Finite F Bh) g => p.val * g)
      (fun p => parabolicHalfCharacter F Bh (ofFinite F Bh p))
      ((CuspidalBlockInduction.blockShape hm).leviProjection (FiniteAdeles F))
      (fun l : FiniteAdelicGL.standardIntegral F (r + 1) => l.val)) :
    HasTensorSource ρ a₀ := by
  obtain ⟨evf, hright, hpar, hcomp⟩ := ev
  have h1 : ∀ (p : AdelicBlockParabolic.Finite F Bh) (g : FiniteAdelicGL F (r + 1)) (a : X),
      evf (p.val * g) a = (parabolicHalfCharacter F Bh (ofFinite F Bh p) : ℂ) •
        CuspidalBlockInduction.inducingFiniteLeviRepresentation hm T
          ((CuspidalBlockInduction.blockShape hm).leviProjection (FiniteAdeles F) p) (evf g a) := hpar
  have h2 : ∀ (p : AdelicBlockParabolic.Finite F Bh) (g : FiniteAdelicGL F (r + 1)) (a : X),
      evf (p.val * g) a = (parabolicHalfCharacter F Bh (ofFinite F Bh p) : ℂ) •
        FiniteTensor.external (fun i => (T i).finiteInfiniteDecomposition.finite.toRepresentation)
          ((CuspidalBlockInduction.blockShape hm).leviProjection (FiniteAdeles F) p) (evf g a) := h1
  have hl : HasFiniteInducingCovariance F r Bh (fun i => (T i).realization)
      (fun i => (T i).finiteInfiniteDecomposition.finite) evf := h2
  exact exists_multiplicityTensorSource F r Bh (fun i => (T i).realization) ρ
    (fun i => (T i).finiteInfiniteDecomposition.finite) evf hl hright hρ
    (fun i => (T i).irreducible) (fun i => (T i).finiteInfiniteDecomposition.nonzero)
    (fun i => (T i).finiteInfiniteDecomposition.irreducible)
    (fun i => (T i).finiteInfiniteDecomposition.admissible) hcomp

end Evaluation

include h in
set_option maxHeartbeats 400000 in
/-- The finite tensor with the presentation-normalized references has a smooth
block tensor source. -/
theorem finiteReferences_hasTensorSource : HasTensorSourceOfNontrivial srcPres a₀ := by
  intro hX
  exact hasTensorSource_of_evaluationData hm
    (CuspidalBlockInduction.finiteReferences hm P).sourceRepresentation_isSmooth
    (CuspidalBlockInduction.realizedFiniteEvaluation hm P h)

local notation "σᵥ" => fun v : FinitePlace F =>
  ((padicField v).canonicalNormalizedProductInduced (CuspidalBlockInduction.blockShape hm)
    (CuspidalBlockInduction.finiteBlockAction P v) :
    Representation ℂ (FiniteLocalGL F (r + 1) v)
      (LocalBlockInduced F (CuspidalBlockInduction.blockShape hm) v
        (CuspidalBlockInduction.finiteBlockAction P v)))

set_option maxHeartbeats 2000000 in
/-- A smooth block tensor source for the source tensor of any finite diagram of the
prescribed constituents gives one irreducible automorphic quotient containing every
prescribed local constituent, under the two analytic inputs. -/
theorem exists_localEmbeddings_of_hasTensorSource
    {U : FinitePlace F → Type u} [∀ v, AddCommGroup (U v)] [∀ v, Module ℂ (U v)]
    {ρ : ∀ v, Representation ℂ (FiniteLocalGL F (r + 1) v) (U v)} {S : Finset (FinitePlace F)}
    (D : TensorSubquotient F (r + 1) ρ (fun v => (A v).obj.representation) S)
    (hcont : EisensteinMeromorphicContinuationStatement.{u})
    (hinj : BlockEisensteinInjectiveOnFiniteRanges F r (CuspidalBlockInduction.blockShape hm)
      (fun i => (T i).realization))
    (hsource : HasTensorSourceOfNontrivial
      (tensorRepresentation F (r + 1) ρ S D.sourceReference D.source_fixed) a₀) :
    ∃ Q : IrreducibleOperatorSubquotient F r, ∀ v : FinitePlace F,
      ∃ f : (A v).obj.representation.IntertwiningMap (Q.subquotient.localRepresentation v),
        Function.Injective f.toLinearMap := by
  have hirr := target_isIrreducible A D
  have : Nontrivial (RestrictedTensor.Space ℂ _ S D.targetReference) :=
    nontrivial_of_isIrreducible hirr
  have hne : Nontrivial (RestrictedTensor.Space ℂ U S D.sourceReference) :=
    nontrivial_of_isSubquotientOf D.subquotient
  obtain ⟨I, _, _, _, κ, δ, j, hj⟩ := hsource hne
  have hsimple := hasSimpleOperatorQuotientWithFiniteType_of_tensorEmbedding F (r + 1)
    κ δ D.subquotient a₀ j hj
  obtain ⟨Y, _, _, aY, ha, σ, ν, hσ, hν, ⟨e, he⟩, U', q, hq⟩ := hsimple
  obtain ⟨U'', p, hp⟩ := exists_freeOperatorQuotient_of_block_subquotient F r
    (CuspidalBlockInduction.blockShape hm) (fun i => (T i).realization)
    (fun i => (T i).isJointlyAdmissible) hcont hinj aY ha σ ν hσ hν U' q hq
  obtain ⟨Q, ⟨j'⟩⟩ := exists_irreducibleOperatorSubquotient_of_freeModule F r aY ha σ hσ U'' p hp
  exact ⟨Q, localEmbeddings A D (j'.symm.toIntertwiningMap.comp e) (j'.symm.injective.comp he)⟩

set_option maxHeartbeats 1000000 in
/-- The source tensor of a diagram in the presentation form is equivalent to the tensor
with the presentation-normalized references. -/
private def presentationReferencesEquiv {E : Finset (FinitePlace F)}
    (D : TensorSubquotient F (r + 1) (σᵥ) (fun v => (A v).obj.representation) E) :
    (srcPres).Equiv (tensorRepresentation F (r + 1) (σᵥ) E D.sourceReference D.source_fixed) :=
  CuspidalBlockInduction.finiteReferencesEquiv hm P h E D.sourceReference D.source_fixed
    D.source_nonzero

include h in
set_option maxHeartbeats 400000 in
/-- An equivalence of the presentation-normalized finite tensor with the source
tensor of a finite diagram of the prescribed constituents gives one irreducible
automorphic quotient containing every prescribed local constituent, under the two
analytic inputs. -/
theorem exists_localEmbeddings_of_finiteReferencesEquiv
    {U : FinitePlace F → Type u} [∀ v, AddCommGroup (U v)] [∀ v, Module ℂ (U v)]
    {ρ : ∀ v, Representation ℂ (FiniteLocalGL F (r + 1) v) (U v)} {S : Finset (FinitePlace F)}
    (D : TensorSubquotient F (r + 1) ρ (fun v => (A v).obj.representation) S)
    (hcont : EisensteinMeromorphicContinuationStatement.{u})
    (hinj : BlockEisensteinInjectiveOnFiniteRanges F r (CuspidalBlockInduction.blockShape hm)
      (fun i => (T i).realization))
    (eq : (srcPres).Equiv (tensorRepresentation F (r + 1) ρ S D.sourceReference D.source_fixed)) :
    ∃ Q : IrreducibleOperatorSubquotient F r, ∀ v : FinitePlace F,
      ∃ f : (A v).obj.representation.IntertwiningMap (Q.subquotient.localRepresentation v),
        Function.Injective f.toLinearMap := by
  have hsrc : HasTensorSourceOfNontrivial
      (tensorRepresentation F (r + 1) ρ S D.sourceReference D.source_fixed) a₀ :=
    HasTensorSourceOfNontrivial.of_equiv eq (finiteReferences_hasTensorSource hm P h)
  exact exists_localEmbeddings_of_hasTensorSource hm A D hcont hinj hsrc

end Langlands.Global.CuspidalInducedFiniteTensor

namespace Langlands.Global

open Langlands.Automorphic
open CuspidalInducedFiniteTensor

set_option maxHeartbeats 400000 in
/-- The meromorphic continuation of Eisenstein series implies the automorphy, at the
finite places, of the prescribed constituents of a cuspidally induced representation. -/
theorem cuspidalInducedConstituentAutomorphy_of_eisensteinContinuation
    (hcont : EisensteinMeromorphicContinuationStatement.{u}) :
    CuspidalInducedConstituentAutomorphyStatement.{u, uQ} := by
  intro F _ _ _ r k m hm T P h A S hsub hfixed
  have hinj := AdelicBlockScalarSections.blockEisensteinInjectivityReduction hcont
    eisensteinGenericInjectivity F r (CuspidalBlockInduction.blockShape hm)
    (fun i => (T i).realization) (fun i => (T i).isJointlyAdmissible)
  let D := CuspidalInducedFiniteTensor.assemble hm P h A S hsub hfixed
  exact exists_localEmbeddings_of_finiteReferencesEquiv hm P h A D hcont hinj
    (presentationReferencesEquiv hm P h A D)

/-- One irreducible automorphic operator subquotient contains every prescribed finite
constituent of the normalized cuspidal induction in its local restriction. -/
theorem cuspidalInducedConstituentAutomorphy :
    CuspidalInducedConstituentAutomorphyStatement.{u, uQ} :=
  cuspidalInducedConstituentAutomorphy_of_eisensteinContinuation
    eisensteinMeromorphicContinuation.{u}

end Langlands.Global
