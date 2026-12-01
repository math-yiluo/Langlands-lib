# The matrix Aubert operator on a binary product of positive ranks

`Langlands.Aubert.General.RationalPointFamily.GL.localFieldMatrixAlternating_binaryProduct_positive`
treats a field `F` with `LocalFieldData F`, positive ranks `a` and `b`, a
witness `h n : LocalFieldMatrixParabolicExactLength T n` for every rank `n`
and a witness `hx : LocalFieldBinaryProductExactLengthStatement`. Write
`D_n` for `localFieldMatrixAlternatingOperator T n (h n)`, the signed sum of
Aubert's Definition 1.5 on the exact finite-length Grothendieck group of
\(\mathrm{GL}_n(F)\). Write `p` for the homogeneous graded product
`LocalFieldGraded.binaryProduct T hx a b`. For every exact class `x` of
rank `a` and every exact class `y` of rank `b` the theorem proves

`D_(a+b) (p x y) = p (D_a x) (D_b y)`.

The Grothendieck groups are those of smooth complex representations of
finite length at carrier universe `max (u + 1) v`.

## Notation

Let `B` be `BlockShape.binary a b ha hb`, the shape with blocks of sizes `a`
and `b`. The map `f := localFieldBinaryLeviTensorMap T ha hb` sends a tensor
of exact classes of `GL_a(F)` and `GL_b(F)` to the class of their external
tensor product on the Levi of `B`. The map `i_B` is normalized induction
along `B` on exact classes, formed from `h (a + b)`.

The module has two private maps:

- `ambientTerm T (h n) C` is `i_C ∘ r_C` on the exact group of
  `GL_n(F)`, for a block shape `C` of `n`. Thus `D_n` is the sum of
  `(-1)^(n - C.length) • ambientTerm T (h n) C` over all `C`.
- `refinedTerm T B hr S` is `i_(B,S) ∘ r_(B,S)` on the exact group of the
  Levi of `B`, for a refinement `S` of `B`. It is formed from normalized
  refined induction and normalized refined Jacquet restriction and a witness
  `hr : LocalFieldMatrixRefinementExactLength T B`. The refined operator
  `localFieldMatrixRefinedAlternatingOperator T B hr` is the sum of
  `(-1)^(refinementSignExponent B S) • refinedTerm T B hr S` over all `S`.

## Refined terms on external tensors

1. The private `refinedTensorIso` concerns a smooth representation `A i` of
   `GL_(B.size i)(F)` for each block `i`. It gives an isomorphism from refined
   induction of the refined Jacquet module of the external tensor of the
   `A i` to the external tensor of the `i_(S i) (r_(S i) (A i))`.
   `RefinedJacquetTensor.localFieldRefinedJacquetTensor` identifies the refined
   Jacquet module of the external tensor with the external tensor of the
   blockwise normalized Jacquet modules. That tensor is transported to the
   refined Levi, which gives
   `AllField.Parabolic.RefinedInductionTensor.inducingRepresentation`.
   `Induction.smoothInducedEquiv` carries this equivalence through smooth
   induction from `refinedParabolic F B S`, after pullback along
   `refinedLeviProjection` and the twist by `refinedParabolicHalfModulus`
   (`twistEquiv`).
   `AllField.Parabolic.refinedInductionTensor` identifies the induced
   representation with the external tensor of the blockwise normalized
   inductions.
2. The private `refinedTensor_eq_class` turns this isomorphism into an
   equality of exact classes (`ofObject_eq_of_iso`).
3. The private `refinedBinaryTensor_eq_class` specializes it to the binary
   shape. By definition, `localFieldBinaryLeviTensorFunctor` sends `(A, C)` to
   the external tensor of the pair family `binaryPairFamilyFunctor`. The
   family of blockwise terms is the pair family of the two factor terms. The
   proof checks this by cases on `Fin 2`.
4. The private `binaryRefinedTerm_objects` evaluates both sides on classes of
   actual finite-length representations `A` and `C`:
   `refinedTerm S (f ([A] ⊗ [C])) = f (ambientTerm (S 0) [A] ⊗ ambientTerm (S 1) [C])`.
   It uses the private `ambientTerm_ofObject`,
   `localFieldBinaryLeviTensorMap_objects` and `map_ofRepresentation`, and
   then step 3.
5. The private `binaryRefinedTerm` states the identity of linear maps
   `refinedTerm S ∘ f = f ∘ (ambientTerm (S 0) ⊗ ambientTerm (S 1))`. It
   follows from step 4 by `TensorProduct.ext` and
   `SmoothRep.FiniteLengthGrothendieckGroup.bilinear_ext`, which says that two
   bilinear maps of exact groups agree once they agree on all pairs of object
   classes.

## The signed sum

The private `binaryAlternatingTensor` proves
`D_B (f (x ⊗ y)) = f (D_a x ⊗ D_b y)`, where `D_B` is
`localFieldMatrixRefinedAlternatingOperator T B hr`. A refinement of `B` is
a pair of block shapes of `a` and of `b`, and `piFinTwoEquiv` gives the
bijection `BlockRefinement B ≃ BlockShape a × BlockShape b`. Bilinear
expansion of `f (D_a x ⊗ D_b y)` gives a sum over pairs `(C₀, C₁)` with sign
`(-1)^(a - C₀.length) * (-1)^(b - C₁.length)`. By definition
`refinementSignExponent B S` is `Σ_i (B.size i - (S i).length)`. For the
binary shape this is `(a - (S 0).length) + (b - (S 1).length)`
(`Fin.sum_univ_two`, `pow_add`). `Fintype.sum_equiv` matches the two sums
term by term, and step 5 identifies the terms.

## Induction commutation

`localFieldMatrixInductionCommutation F T (a + b) B` supplies `hr` and the
identity `D_(a+b) ∘ i_B = i_B ∘ D_B`. Its witness for the ambient functors
proves the same proposition `LocalFieldMatrixParabolicExactLength T (a + b)`
as `h (a + b)`. By proof irrelevance, its operator and induction map are
therefore those formed from `h (a + b)`.
`localFieldBinaryLeviTensorMap_induced`, applied to `h (a + b)` and `hx`,
gives `i_B (f (x ⊗ y)) = p x y`. The theorem is the chain

`D_(a+b) (p x y) = D_(a+b) (i_B (f (x ⊗ y))) = i_B (D_B (f (x ⊗ y)))
= i_B (f (D_a x ⊗ D_b y)) = p (D_a x) (D_b y)`.

## Source

Aubert, *Dualité dans le groupe de Grothendieck de la catégorie des
représentations lisses de longueur finie d'un groupe réductif p-adique*,
Trans. Amer. Math. Soc. 347 (1995) (`aubert-1995-duality`). On printed
p. 2184, just before Definition 2.1, Aubert takes
\(\pi_1 \in \mathcal R(G_{\alpha_1})\) and
\(\pi_2 \in \mathcal R(G_{\alpha_2})\). He states
\(D_{G_{\alpha_1+\alpha_2}}(\pi_1 \times \pi_2) = i(D_{G_\alpha}(\pi_1 \otimes \pi_2))\)
as a consequence of Theorem 1.7, and
\(D_{G_\alpha}(\pi_1 \otimes \pi_2) = D_{G_{\alpha_1}}(\pi_1) \otimes D_{G_{\alpha_2}}(\pi_2)\)
as a consequence of Definition 1.5. The printed text cites assertion (1) of
Theorem 1.7. The identity used is the first equality of assertion (2),
\(D_G \circ i_{L_J} = i_{L_J} \circ D_{L_J}\), on printed p. 2181.

The theorem here follows that paragraph:

- the first identity is `localFieldMatrixInductionCommutation` for the
  binary shape;
- `D_B` is Definition 1.5 for the Levi of `B`. A refinement `S` corresponds
  to a subset `K` of the simple roots of that Levi, and
  `refinementSignExponent B S` is `|K|`;
- the second identity is `binaryAlternatingTensor`. Aubert states it without
  proof. Here it rests on the refined Jacquet and induction tensor theorems of
  steps 1 to 5;
- Aubert identifies \(\mathcal R(G_\alpha)\) with
  \(\mathcal R(G_{\alpha_1}) \otimes \mathcal R(G_{\alpha_2})\)
  (citing Zelevinsky, Prop. 1.5). Here only the map `f` from the tensor
  product is used, and the proof needs no inverse of it.

## Dependencies

Lean reports the axioms `propext`, `Classical.choice` and `Quot.sound` for
the theorem. Its inputs are the following; the modules are under
`Langlands.Representation` except the `AllField` one, which is under
`Langlands.AllField.Representation`.

| Input | Module | Use |
| --- | --- | --- |
| `localFieldMatrixInductionCommutation` | `Aubert.General.LocalFieldMatrixInductionCommutationProof` | `hr` and `D_(a+b) ∘ i_B = i_B ∘ D_B` |
| `localFieldBinaryLeviTensorMap`, `localFieldBinaryLeviTensorMap_objects`, `localFieldBinaryLeviTensorMap_induced`, `localFieldBinaryLeviTensorFunctor` | `Aubert.General.LocalFieldProductLeviGrothendieck` | the map `f`, its values on object classes and `i_B ∘ f = p` |
| `RefinedJacquetTensor.localFieldRefinedJacquetTensor` | `Parabolic.LocalFieldRefinedJacquetTensorProof` | refined Jacquet module of an external tensor (step 1) |
| `AllField.Parabolic.refinedInductionTensor` | `Parabolic.RefinedInductionTensorProof` (`AllField`) | refined induction of an external tensor (step 1) |
| `Induction.smoothInducedEquiv` | `Induction.Equivalences` | induction of an equivalence (step 1) |

The constants that the theorem reaches were computed at Library commit
`eab853d077ce9b9ee1b398332f8ddb9f461f2e47`, by the method of the
[GL rational comparison inventory](../../../../notes/aubert/gl-rational-comparison-dependencies.md).
Every reached constant of a module under `Langlands` was expanded through
`Lean.ConstantInfo.getUsedConstantsAsSet`. A classification-module constant
is one defined in a module under `Langlands.Representation.Classification`,
`Langlands.AllField.Representation.Classification`,
`Langlands.AllFieldBZ.Representation.Classification` or
`Langlands.Representation.LanglandsClassification`.

The theorem reaches 8,173 project constants in 857 modules, among them 130
classification-module constants (108 theorems) in 22 modules. These are the
129 constants reached by `localFieldMatrixInductionCommutation`, described
on [its page](LocalFieldMatrixInductionCommutationProof.md), and
`Langlands.Classification.ProductLengthProof.selfMatching_of_finiteLength`
of `Langlands.Representation.Classification.NormalizedProductFiniteLengthProof`.
That lemma says that a finite-length representation has the same
Jordan–Hölder factors as itself. It is reached through the finite-length
proof for the binary Levi tensor that `localFieldBinaryLeviTensorMap` uses.
The two refined tensor theorems reach no classification-module constant.
