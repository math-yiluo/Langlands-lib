# Proof of involutivity of the support-adjusted graded Aubert operator

`Langlands.Aubert.LocalFieldGraded.localFieldGradedAdjustedInvolutivity`
has type `LocalFieldGradedAdjustedInvolutivityStatement.{u, v}`, with no
further hypotheses. [Statement](LocalFieldGradedAdjustedInvolutivityStatement.md)
It covers every field `F` with `LocalFieldData F`, of characteristic zero or
positive characteristic, and the whole direct sum over all ranks `n ≥ 0`,
including `n = 0`. The carrier universe of the representations is
`max (u + 1) v`.

The module also proves the public theorem
`localFieldMatrixAlternatingOperator_commutes_sign`, the commutation of the
unadjusted operator with the support sign in a single rank (step 2 below).

## Notation

Write `R_n` for the exact finite-length Grothendieck group
`GeneralLinear.FiniteLengthGrothendieckGroup n F` of `GL_n(F)`. For a block
shape `C` of `n` and a witness `h : LocalFieldMatrixParabolicExactLength T n`,
`SmoothRep.FiniteLengthGrothendieckGroup.map` turns normalized parabolic
induction and normalized Jacquet restriction along `C` into integer-linear
maps `i_C` and `r_C` between `R_n` and the Grothendieck group of the Levi
subgroup of `C`. On the class `[M]` of a finite-length `M`, `i_C (r_C [M])`
is the class of `I_C (J_C M)` (`map_ofRepresentation`).

- `D_n = localFieldMatrixAlternatingOperator T n h` is
  `Σ_C (-1)^(n - C.length) i_C ∘ r_C`.
- `supportSign T n` sends the class of an irreducible `A` to `(-1)^(n - k)`,
  where `k` is the number of cuspidal factors, with multiplicity, of the
  supercuspidal support of `A`.
- `adjustOperator T n E` sends the class of an irreducible `A` to
  `supportSign T n [A] • E [A]` (`adjustOperator_irreducible`), extended
  additively. Put `S_n = adjustOperator T n LinearMap.id`; by `adjust_comp`,
  `adjustOperator T n E = E ∘ S_n` for every `E`.
- `gradedAdjustedOperator T h` is `DirectSum.lmap` of the rankwise operators
  `adjustOperator T n D_n`, where `D_n` is built from `h n`.

## Witness

The statement asks for a witness `h n` in every rank. The proof takes
`h n = (localFieldMatrixInvolutivity F T n).choose`, the witness for which
the matrix involutivity theorem proves `D_n ∘ D_n = id`. Steps 1 and 2 hold
for an arbitrary witness.

## Proof

1. *A cut term carries the sign of its input* (private
   `sign_cut_of_irreducible`). Let `n > 0`, let `C` be a block shape of `n`
   and let `A` be an irreducible smooth representation of `GL_n(F)`. Then
   `S_n (i_C (r_C [A])) = supportSign T n [A] • i_C (r_C [A])`.
   - `AllFieldBZ.glSupercuspidalEmbedding` gives cuspidal data
     `ρ : Fin k → CuspidalDatum T` with `IsCuspidalSubrepresentation ρ A`:
     `A` embeds in the product of supercuspidal representatives of the
     `ρ j`. The theorem `IsCuspidalSubrepresentation.isCuspidalConstituent`
     weakens this to `IsCuspidalConstituent ρ A`, so that, with
     `s = List.ofFn ρ`, `IsSupercuspidalSupport A s` holds. Unfolding
     `IsCuspidalConstituent` gives `Σ_j (ρ j).rank = n`, supercuspidal
     representatives `V j` of the `ρ j`, and that `A` is a subquotient of
     `T.cuspidalProductInduced ρ _ V`. This is normalized product induction
     along `B = T.cuspidalShape ρ _`, which unfolds to `I_B σ`, normalized
     parabolic induction of the external tensor product
     `σ = FiniteTensor.externalSmoothObject (fun j => (V j).obj)`.
   - `AllFieldBZ.CuspidalSupport.glCuspidalTensor` shows that `σ` is
     irreducible, hence of finite length, and `IsLeviCuspidal B`. Its
     second component is `IsLeviQuasicuspidal B`.
   - `localFieldMatrixQuasicuspidalCutConstituentSupport`, applied to `σ`
     and to `A`, shows that every irreducible subquotient `Q` of
     `P = I_C (J_C A)` is a subquotient of `I_B σ`. The same `ρ`, `V` then
     witness `IsSupercuspidalSupport Q s`.
   - `supportSign_of_support` gives `supportSign T n [Q] = (-1)^(n - card s)`
     for every such `Q`, and the same value for `A`.
     `sign_of_constituents` turns this equality on all irreducible
     subquotients of `P` into `S_n [P] = (-1)^(n - card s) • [P]`, through
     the composition factors of `P`. The class `[P]` is `i_C (r_C [A])`.

2. *Commutation in each rank* (`localFieldMatrixAlternatingOperator_commutes_sign`).
   For every `n` and every witness, `S_n ∘ D_n = D_n ∘ S_n`.
   - If `n = 0`, `localFieldMatrixAlternatingOperator_rankZero` gives
     `D_0 = id`, and both sides are `S_0`.
   - If `n > 0`, `ext_irreducible` reduces the identity to the classes of
     irreducible `A`. There `S_n [A] = ε • [A]` with
     `ε = supportSign T n [A]` (`adjustOperator_irreducible`). Unfolding
     `D_n` into its finite sum over block shapes, `S_n` and `D_n` are
     additive, and each term `(-1)^(n - C.length) • i_C (r_C [A])` is
     multiplied by `ε` under `S_n`, by step 1. Integer scalars commute
     (`smul_comm`).

3. *The square in each rank* (private `adjustedOperator_square`). If
   `D_n ∘ D_n = id`, then `adjustOperator T n D_n` squares to the identity.
   Indeed `adjustOperator T n D_n = D_n ∘ S_n` (`adjust_comp`),
   `S_n ∘ S_n = id` (`sign_square`, since the sign is `±1`), and step 2 gives
   `D_n (S_n (D_n (S_n x))) = D_n (D_n (S_n (S_n x))) = x`.

4. *The graded operator.* `DirectSum.linearMap_ext` reduces the identity
   `d ∘ d = id`, for `d = gradedAdjustedOperator T h`, to the homogeneous
   components. On the inclusion of `x ∈ R_n`,
   `gradedAdjustedOperator_homogeneous`, used twice, evaluates `d (d x)` as
   the inclusion of `adjustOperator T n D_n` applied twice to `x`. Step 3,
   with the involutivity of `D_n` given by
   `(localFieldMatrixInvolutivity F T n).choose_spec`, gives `x`.

## Source

The statement is the involutivity of the operator `D` of Aubert, *Dualité
dans le groupe de Grothendieck de la catégorie des représentations lisses de
longueur finie d'un groupe réductif p-adique*, Trans. Amer. Math. Soc. 347
(1995), Definition 2.1, printed p. 2184 (`aubert-1995-duality`). Definition 2.1
sets `D(π) = (-1)^{|I|} D_{G_n}(π)` for `π` irreducible in the class `𝒲(I)`
of Notation 1.6 (printed p. 2181), that is, with cuspidal support on the
standard Levi subgroup of type `I`. For `GL_n` and a support with `k` cuspidal
factors, `|I| = n - k`; this is `supportSign`. In the article the
involutivity of `D` follows from Theorem 2.3, printed p. 2185, which
identifies `D` with Zelevinsky's involution.

The Lean proof does not use that identification. It combines two facts:
the unadjusted operator `D_{G_n}` is an involution (Theorem 1.7(3), printed
p. 2181, here `localFieldMatrixInvolutivity`), and every term `i_C ∘ r_C`
keeps an irreducible representation inside its class `𝒲(I)`. The second
fact is the constituent-support corollary of Bernstein and Zelevinsky,
*Induced representations of reductive p-adic groups I*, Ann. Sci. ÉNS (4) 10
(1977), Geometrical Lemma 2.12 and Corollary 2.13, printed pp. 448–449
(`bernstein-zelevinsky-1977-induced-i`), here
`localFieldMatrixQuasicuspidalCutConstituentSupport`. The two facts make
`D_{G_n}` commute with the sign, and the composite of two commuting
involutions is an involution.

## Dependencies

The proof depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`. The declarations it uses directly are the following.

| Input | Module | Use |
| --- | --- | --- |
| `localFieldMatrixInvolutivity` | `Langlands.Representation.Aubert.General.LocalFieldMatrixInvolutivityProof` | witness and `D_n ∘ D_n = id` (step 4) |
| `localFieldMatrixQuasicuspidalCutConstituentSupport` | `Langlands.Representation.Aubert.General.LocalFieldMatrixQuasicuspidalCutClassProof` | constituents of a cut term (step 1) |
| `localFieldMatrixAlternatingOperator_rankZero` | `Langlands.Representation.Aubert.General.LocalFieldMatrixInductionCommutationProof` | rank zero (step 2) |
| `AllFieldBZ.glSupercuspidalEmbedding` | `Langlands.AllFieldBZ.Representation.Classification.SupercuspidalEmbeddingProof` | supercuspidal product containing `A` (step 1) |
| `AllFieldBZ.CuspidalSupport.glCuspidalTensor` | `Langlands.AllFieldBZ.Representation.CuspidalSupport.CuspidalTensorProof` | the inducing tensor is irreducible and quasicuspidal (step 1) |
| `supportSign_of_support`, `adjustOperator_irreducible` | `Langlands.Representation.Aubert.LocalFieldSupportSign` | sign from a support; adjusted operator on irreducibles (steps 1, 2) |
| `ext_irreducible`, `sign_of_constituents`, `adjust_comp`, `sign_square` | `Langlands.Representation.Aubert.LocalFieldSupportSignLawsProof` | reduction to irreducibles, Jordan–Hölder scaling, the composite, the square (steps 1–3) |
| `gradedAdjustedOperator_homogeneous` | `Langlands.Representation.Aubert.LocalFieldGradedAdjustedOperator` | homogeneous components (step 4) |

The definition of `supportSign`, part of the statement, uses
`AllFieldBZ.glSupercuspidalEmbedding` for the existence of a support and
`AllFieldBZ.glSupercuspidalSupportUniqueness` for the independence of the
count.

### Transitive dependencies

The traversal was computed at Library commit
`be365dd70f1f96fa2af1c43696f5ca70998bb4ae`. Starting from a root, every
reached constant was expanded through
`Lean.ConstantInfo.getUsedConstantsAsSet`, which covers types and values,
together with the constructors of inductive types and the right-hand sides
of recursor rules. A project constant is one defined in a module under
`Langlands`. A classification-module constant is one whose defining module
lies under `Langlands.Representation.Classification`,
`Langlands.AllField.Representation.Classification`,
`Langlands.AllFieldBZ.Representation.Classification` or
`Langlands.Representation.LanglandsClassification`. The counts include
auxiliary constants generated by Lean, such as `_proof_` lemmas.

| Traversal root | Project constants | Project modules | Classification-module constants | Of these, theorems | Classification modules |
| --- | ---: | ---: | ---: | ---: | ---: |
| `localFieldGradedAdjustedInvolutivity` | 8,173 | 886 | 163 | 123 | 29 |
| `LocalFieldGradedAdjustedInvolutivityStatement` | 4,919 | 488 | 54 | 30 | 11 |
| `localFieldMatrixInvolutivity` | 8,043 | 856 | 136 | 113 | 22 |
| `localFieldMatrixQuasicuspidalCutConstituentSupport` | 7,782 | 844 | 125 | 103 | 21 |
| `AllFieldBZ.glSupercuspidalEmbedding` | 1,083 | 120 | 39 | 21 | 9 |
| `AllFieldBZ.CuspidalSupport.glCuspidalTensor` | 121 | 20 | 4 | 0 | 1 |

- Apart from the four declarations of this module, every project constant
  reached from the theorem is reached from the statement, from
  `localFieldMatrixInvolutivity`,
  `localFieldMatrixQuasicuspidalCutConstituentSupport`,
  `AllFieldBZ.glSupercuspidalEmbedding`,
  `AllFieldBZ.CuspidalSupport.glCuspidalTensor`, or from the seven lemmas
  in the last three rows of the first table.
- Every classification-module constant reached from the theorem is reached
  from the statement, from `localFieldMatrixInvolutivity` or from
  `localFieldMatrixQuasicuspidalCutConstituentSupport`. The 54 of the
  statement come from the definition of `supportSign`: they include
  `AllFieldBZ.glSupercuspidalEmbedding`,
  `AllFieldBZ.glSupercuspidalSupportUniqueness` and the definitions of
  cuspidal data and supercuspidal supports.
- The traversal reaches no constant of
  `Langlands.Representation.LanglandsClassification`.

The page [LocalFieldMatrixInvolutivityProof](General/LocalFieldMatrixInvolutivityProof.md)
describes the classification-module constants reached by
`localFieldMatrixInvolutivity`, and the page
[LocalFieldMatrixInductionCommutationProof](General/LocalFieldMatrixInductionCommutationProof.md)
those reached through induction commutation, which
`localFieldMatrixQuasicuspidalCutConstituentSupport` also uses.
