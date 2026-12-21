# Theorem B.2.3(5) from the self-adjunction of the Aubert functor

Module: `Langlands.Representation.Aubert.General.RationalAubertOppositeInductionSelfAdjoint`.

## Mathematical content

Let `G` be a connected reductive group over a nonarchimedean local field `k`, with
standard parabolic `P_K = M_K ⋉ U_K` and opposite parabolic `P̄ = M_K ⋉ Ū` given by a
standard cocharacter `ζ` of `K`. Write `D_G` and `D_M` for the connected Aubert functors of
`G(k)` and `M_K(k)`, `i_P`, `i_{P̄}` for normalized induction and `r_P`, `r_{P̄}` for the
normalized Jacquet functors. Write `𝒞_G` and `𝒞_M` for the categories of finite-length complex
smooth representations, and `V` for the smooth contragredient on them.

The module proves that Theorem B.2.3(5) of AGIKMS, a natural isomorphism
`D_G ∘ i_P ≅ i_{P̄} ∘ D_M` on `𝒞_M` (`RationalAubertOppositeInductionStatement`), follows
from two hypotheses:

- **self-adjointness** (`RationalAubertSelfAdjunctionStatement`): on `𝒞_G` the composite
  `H = V ∘ D_G : 𝒞_Gᵒᵖ → 𝒞_G` is left adjoint to itself read on opposite categories, i.e.
  `Hᵒᵖ ⊣ H`. Concretely `Hom(A, V D_G B) ≅ Hom(B, V D_G A)` naturally, which says that the
  Aubert functor is self-adjoint for the pairing given by the contragredient;
- **Jacquet compatibility** (`RationalAubertFunctorJacquetStatement`):
  `r_P ∘ D_G ≅ D_M ∘ r_{P̄}` on `𝒞_G`.

The argument runs as follows. `V` is an anti-equivalence of `𝒞_G` (bidual evaluation), so
self-adjointness gives an adjunction `D_G ⊣ V D_G V`; the same holds for `M_K(k)`. By Frobenius
reciprocity `r_P ⊣ i_P` and `r_{P̄} ⊣ i_{P̄}`, so the Jacquet compatibility and uniqueness of
right adjoints give `V D_G V ∘ i_P ≅ i_{P̄} ∘ V D_M V`. Induction commutes with `V`,
both from `P` (`rationalNaturalInductionDuality`) and from `P̄`
(`canonicalOppositeInductionDuality`). Removing `V` from both sides then gives the
statement. The abstract version of this argument is
`Langlands.Endoscopy.CoTempered.inductionIsoOfSelfAdjointOn`.

The self-adjointness hypothesis is proved in the Library (`rationalAubertAdjunction`), so
`rationalAubertOppositeInductionStatement_of_jacquet` derives the statement from the
Jacquet compatibility alone.

The self-adjointness for `M_K(k)` is not a separate hypothesis. The Aubert functor of
`M_K(k)` (`rationalLeviAubertFunctor`) is the Aubert functor of the Levi scheme `M_K`,
transported along the topological group isomorphism `M_K(k) ≃ levi i ν K`. The module
transports the self-adjunction of the Levi scheme along this isomorphism, using that pullback
commutes with the contragredient.

## Declarations

Generic category theory, namespace `Langlands.Endoscopy.CoTempered`:

- `restrictFullSubcategoryEquivalence e P Q hF hG : P.FullSubcategory ≌ Q.FullSubcategory`:
  the restriction of an equivalence `e : A ≌ B` whose functor sends `P` into `Q` and whose
  inverse sends `Q` into `P`. It is built like Mathlib's
  `Equivalence.congrFullSubcategory`, but needs neither closure under isomorphisms nor an
  equality of properties.
- `rightOpIso α : F.rightOp ≅ G.rightOp` for `α : F ≅ G` with `F G : Aᵒᵖ ⥤ B`.
- `liftConjugateIso e P Q hF hG D hD`: the lift of `e.inverse ⋙ D ⋙ e.functor` to `Q` is
  isomorphic (by `Iso.refl`) to the conjugate of the lift of `D` to `P` by the restricted
  equivalence.
- `selfAdjunctionOfEquivalence E VA VB DA DB c d sA`: from an equivalence `E : A ≌ B`,
  `c : E.functor.op ⋙ VB ≅ VA ⋙ E.functor`, `d : DB ≅ E.inverse ⋙ DA ⋙ E.functor` and
  `sA : (DA.op ⋙ VA).rightOp ⊣ DA.op ⋙ VA`, it gives
  `(DB.op ⋙ VB).rightOp ⊣ DB.op ⋙ VB`.

Namespace `Langlands.SmoothRep`:

- `finiteLengthDualityNatIso F hF hcM hcH ha E hE`: a family `E A hA : (F A)∨ ≅ F (A∨)`
  indexed by admissible `A` and natural in `A` (`hE`) gives a natural isomorphism
  `Fl.op ⋙ V_H ⋙ ι ≅ V_M ⋙ ι ⋙ F` of functors on finite-length representations. Here `Fl` is
  the lift of `F`, `V_H` and `V_M` are the `finiteLengthContragredient`s, and `ha` says that
  finite length implies admissible.

Namespace `Langlands.Aubert.General.RationalPointFamily`:

- `standardLevi_contragredientPreservesFiniteLength hG i ν hi hν K`: the smooth
  contragredient of `M_K(k)` preserves finite length. `M_K(k)` is the dynamic centralizer of
  a standard cocharacter, so this is `dynamicLeviContragredientFiniteLength`.
- `RationalAubertSelfAdjunctionStatement : Prop`. For all `k`, `G`, `hG`, `T`, `i`, `ν`,
  `hi`, `hν` and `[LinearOrder (aubertRoots hG i ν)]` it asserts
  `Nonempty (H.rightOp ⊣ H)`, where
  `H = (rationalAubertAction hG i ν hi hν).op ⋙ rationalFiniteLengthContragredient hG`.
- `rationalAubertOppositeInductionStatement_of_selfAdjunction_of_jacquet hS hJac`:
  `RationalAubertSelfAdjunctionStatement` and `RationalAubertFunctorJacquetStatement` imply
  `RationalAubertOppositeInductionStatement`.
- `rationalAubertSelfAdjunctionStatement_holds : RationalAubertSelfAdjunctionStatement`:
  the self-adjointness hypothesis holds; it is `rationalAubertAdjunction`
  (`RationalAubertAdjunction`).
- `rationalAubertOppositeInductionStatement_of_jacquet hJac`:
  `RationalAubertFunctorJacquetStatement` alone implies
  `RationalAubertOppositeInductionStatement`, by the main theorem and
  `rationalAubertSelfAdjunctionStatement_holds`. Theorem B.2.3(5) therefore reduces to the
  Jacquet compatibility.

## Proof

The main theorem applies `inductionIsoOfSelfAdjointOn` on the finite-length subcategories,
with these inputs:

- the adjunctions `FrobeniusAdjunction.normalizedFrobeniusAdjunction` of `P_K` and `P̄`, and
  the finite-length preservation of `r_P`, `r_{P̄}`, `i_P`, `i_{P̄}`, `D_G` and `D_M`
  (`RationalAubertOppositeInduction`);
- `V_G = rationalFiniteLengthContragredient hG` with bidual isomorphism the unit of
  `rationalFiniteLengthContragredientEquivalence hG`. `V_M` is `finiteLengthContragredient`
  of `levi i ν K`, with `finiteLengthBidualIso`. The inputs for `V_M` are
  `standardLevi_contragredientPreservesFiniteLength`, `standardLevi_compactOpenCofinal`, and
  `standardLevi_isAdmissible_of_hasFiniteLength` with `dynamicLeviFiniteLengthAdmissible`;
- the self-adjunction of `G(k)` from the hypothesis. The self-adjunction of `M_K(k)` comes
  from the hypothesis for the Levi scheme by `selfAdjunctionOfEquivalence`, applied to the
  restriction of `(pullbackEquivalence e).symm` to finite length
  (`e = leviRationalPointHomeomorph i ν K`). The contragredient comparison `c` has
  components `contragredientPullbackIso e.symm` and naturality
  `contragredientPullbackIso_natural`. The comparison `d` is `liftConjugateIso`;
- the Jacquet compatibility from the hypothesis;
- the induction dualities `finiteLengthDualityNatIso` applied to
  `rationalNaturalInductionDuality` (with `isClosed_standard_parabolic` and
  `continuous_standard_projection`) and to `canonicalOppositeInductionDuality`.

The main theorem is elaborated with `maxHeartbeats 1800000`, the budget of
`rationalAubertOppositeInductionStatement_of_involutivity_of_jacquet`. The namespace uses
`backward.isDefEq.respectTransparency.types false`, as `RationalAubertOppositeInduction`
does.

## Relation to the source

AGIKMS (Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3), Appendix B, Theorem
B.2.3(5), p. 159, states `D_G(i_P σ) ≅ i_{P̄}(D_M σ)` for finite-length `σ`. The paper
gives no argument for (5) and cites Bernstein's notes (Theorem 31(4)) for it. The module
derives the natural form of the statement from the self-adjointness and the Jacquet
compatibility of the Aubert functor, through uniqueness of adjoints. The
Library also holds a second reduction,
`rationalAubertOppositeInductionStatement_of_involutivity_of_jacquet`, which uses
involutivity `D_G ∘ D_G ≅ id` instead of self-adjointness.
