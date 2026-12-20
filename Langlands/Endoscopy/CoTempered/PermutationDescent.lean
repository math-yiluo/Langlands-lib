import Langlands.Endoscopy.CoTempered.StageDescent
import Langlands.Endoscopy.Classification.LocalIntertwining

/-! # Realizing the permutation operators by actual normalized operators -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining
open scoped TensorProduct

universe u v w i g r o k n m

namespace Presentation

section Permutation

variable {E : Blocks.{u,v,w}} {S T : Level.{u,v,w,i,g,r,o,m} E} {t : ℕ}

/-- The merged general linear induction of a presentation as a parabolic model:
the block parabolic of its shape, with the Levi projection, the Levi section and
the inflated normalizing character. Its normalized induction of the merged Levi
representation is `Merged.space`. -/
def Merged.model {D : Presentation.{u,v,w,i,g,r,o,k,n,m} S T t} (A : D.Merged)
    (hc : IsClosed (A.shape.parabolic E.E : Set (GeneralLinear A.rank E.E))) :
    Classification.ParabolicModel (GeneralLinear A.rank E.E) (A.shape.Levi E.E) where
  P := A.shape.parabolic E.E
  closed := hc
  project := A.shape.leviProjection E.E
  lift := A.shape.leviInParabolic E.E
  section_eq := A.shape.leviProjection_section E.E
  contProject := (A.shape.leviProjectionContinuous E.E).continuous
  contLift := (A.shape.leviInParabolicContinuous E.E).continuous
  half := A.shape.inflateCharacter A.half

set_option maxHeartbeats 900000 in
/-- Analytic realization of the block-preserving permutations of `D` through the
merged general linear induction `A`. For each permutation `σ`, `w σ` is a
representative in Levi coordinates and `op σ` the actual normalized operator of
`A` with its extension. For each class `c` the top induction is staged through an
outer Levi `GL × S.G` whose first factor carries the merged induction and whose
second factor carries the class itself (`inner c`), and every permutation is a
normalized Weyl operator of a representative of that Levi (`permute`). No descent
identity is assumed. -/
structure PermutationRealization (D : Presentation.{u,v,w,i,g,r,o,k,n,m} S T t)
    (A : D.Merged) (hc : IsClosed (A.shape.parabolic E.E : Set (GeneralLinear A.rank E.E)))
    [LocallyCompactSpace T.G] [NonarchimedeanGroup T.G]
    [SecondCountableTopology T.G] [LocallyCompactSpace S.G] [NonarchimedeanGroup S.G]
    [LocallyCompactSpace (GeneralLinear A.rank E.E)]
    [NonarchimedeanGroup (GeneralLinear A.rank E.E)] where
  w : {σ : Equiv.Perm (Fin t) // ∀ j, D.block (σ j) = D.block j} → (A.model hc).Lift
  op : ∀ σ, Classification.ParabolicModel.Operator A.levi.representation (w σ)
  inner : ∀ c : S.Irr, StageView (D.ind c)
      (A.shape.inducingRepresentation A.half A.levi.representation)
      ((S.model c).representation.comp (⊤ : Subgroup S.G).subtype)
  [compact : CompactSpace (Induction.LeftQuotient (A.shape.parabolic E.E))]
  permute : ∀ (c : S.Irr) σ, (inner c).InnerLine (D.op c (D.perm σ))
  factor : ∀ (c : S.Irr) σ, (permute c σ).FirstFactor (op σ).selfMap.toLinearMap
  representative : ∀ (c : S.Irr) σ, (factor c σ).w₁ = (w σ).rep

end Permutation

end Presentation

/-- KMSW Lemma 2.7.2 for the block-preserving permutations (AGIKMS §6.2, proof
of Lemma 6.2.1): an analytic realization through the merged general linear
induction `A` yields permutation data on `A` whose operator for each `σ` is the
actual normalized self-intertwiner `(op σ).selfMap` of `A`. -/
def PermutationDescentStatement : Prop :=
  ∀ {E : Blocks.{u,v,w}} {S T : Level.{u,v,w,i,g,r,o,m} E} {t : ℕ}
    (D : Presentation.{u,v,w,i,g,r,o,k,n,m} S T t) (A : D.Merged)
    (hc : IsClosed (A.shape.parabolic E.E : Set (GeneralLinear A.rank E.E)))
    [LocallyCompactSpace T.G] [NonarchimedeanGroup T.G] [SecondCountableTopology T.G]
    [LocallyCompactSpace S.G] [NonarchimedeanGroup S.G]
    [LocallyCompactSpace (GeneralLinear A.rank E.E)]
    [NonarchimedeanGroup (GeneralLinear A.rank E.E)]
    (X : D.PermutationRealization A hc),
    ∃ Q : D.Permutations, ∃ h : Q.gl = A, ∀ σ, h ▸ Q.R σ = (X.op σ).selfMap.toLinearMap

end Langlands.Endoscopy.CoTempered
