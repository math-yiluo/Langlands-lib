# Constant terms and cuspidality on a cover of the adelic general linear group

The module `Langlands.Covering.GenuineConstantTerms` defines constant terms along the standard
maximal block parabolic subgroups, and cuspidality, for functions on a group `E` with
homomorphisms `p : E →* AdelicGL K r` and `s : RationalGL K r →* E`. The constant terms are
defined only for a `UnipotentLiftFamily p s`, which certifies that `s` lifts the rational
embedding: `p.comp s = AdelicGL.rational K r`. The module is meant for the adelic metaplectic
covers of `GL_r`, where `GL_r(K)` and the unipotent radicals lift to the cover. All declarations
are in the namespace `Langlands.Covering.GenuineAutomorphic`.

## Scope: number fields

Throughout, `K` is a number field (the hypothesis `[NumberField K]`), `Adeles K` is its adele
ring and `AdelicGL K r` is `GL_r(𝔸_K)`. Both cited sources work over number fields: Cogdell
notes that automorphic forms make sense over any global field and then restricts to number
fields (Lecture 2, printed p. 16), and Takeda fixes a number field throughout (printed p. 201).
The module does not cover global function fields. Its proof that lifts agree with the rational
lift divides by the exponent of the kernel in `K`, which is impossible in characteristic `p`
when `p` divides that exponent. The Library's constant terms on `GL_n` in
`Langlands.Automorphic.ConstantTerm`, which this module follows, are also stated over number
fields.

## Lifts of the unipotent radicals

For `h : a + b = r`, `AdelicBlockUnipotent K a b` is the additive group of `a × b` matrices over
`Adeles K`, written multiplicatively; `blockUnipotent h` identifies it with the unipotent radical
of the standard `(a, b)` block parabolic subgroup of `GL_r(𝔸_K)`. `IsUnipotentLift p h u` says
that the homomorphism `u` from this group to `E` lifts `blockUnipotent h` through `p`:
`p (u X) = blockUnipotent h X` for every adelic matrix `X`.

The kernel of a metaplectic cover is central and finite. Under these two hypotheses, stated as
`hcent` (every element of the kernel of `p` is central) and `hker` (every element of the kernel
is killed by a fixed positive integer `n`), lifts are rigid:

- `eq_one_of_divisible`: a map from a vector space over `K` to `E` that sends `0` to `1`, turns
  sums into products in reverse order and takes values killed by `n` is trivial, because every
  vector is `n` times another vector.
- `IsUnipotentLift.unique`: two lifts of the same unipotent radical are equal. Their quotient is
  a map from the adelic matrices, a vector space over `K`, into the kernel of `p`; centrality
  makes it turn sums into products.
- `IsUnipotentLift.apply_rational`: if `p ∘ s` is the rational embedding `AdelicGL.rational`
  (hypothesis `hs`), a lift `u` agrees with `s` on the rational unipotent matrices:
  `u (C.map (diagonal K)) = s (blockUnipotent h C)`. The quotient of the two maps the rational
  matrices into the kernel of `p`.

A `UnipotentLiftFamily p s` (requiring a topology on `E`) consists of

- `comp_rational`: `p.comp s = AdelicGL.rational K r`, so `s` lifts the rational embedding of
  `GL_r(K)` into `GL_r(𝔸_K)` (in pointwise form `UnipotentLiftFamily.map_rational`);

and, for every block shape `h : a + b = r`, a homomorphism `lift h` with

- `isUnipotentLift`: `lift h` lifts `blockUnipotent h` through `p`;
- `continuous_lift`: `lift h` is continuous;
- `lift_rational`: `lift h` agrees with `s` on the rational unipotent matrices.

`UnipotentLiftFamily.ofCentralKernel` builds a family from continuous lifts when `p ∘ s` is the
rational embedding and the kernel of `p` is central of finite exponent; it supplies
`comp_rational` from the hypothesis `hs` and `lift_rational` by
`IsUnipotentLift.apply_rational`. Under the same kernel hypotheses
`UnipotentLiftFamily.lift_eq` shows that any two families have the same lifts.

## Constant terms

- `rationalInvariantFunctions s` is the space of continuous functions `φ : E → ℂ` that are left
  invariant under the image of `s` (`φ (s γ * e) = φ e`), that is, continuous functions on
  `s(GL_r(K)) \ E`. It is a complex subspace of `C(E, ℂ)`, defined for any homomorphism `s`; the
  constant terms below use it only together with a family `U : UnipotentLiftFamily p s`, so
  there `s` lifts the rational embedding.
- `constantTermIntegrand u φ e` is the auxiliary function `X ↦ φ (u (X̃) * e)` on matrices over
  `𝔸_K / K`, computed through the chosen lift `X̃ = matrixLift X` of `X` to adelic matrices. It is
  defined for any homomorphism `u` and function `φ`, but it is the integrand of a constant term
  only when `u` agrees with `s` on rational matrices and `φ` is `s`-invariant. Under exactly
  these hypotheses `constantTermIntegrand_mk` shows that any lift of `X` gives the same value.
  `continuous_constantTermIntegrand` and `integrable_constantTermIntegrand` add continuity of `φ`
  and `u` and continuity of multiplication on `E`.
- For a lift family `U` and a block shape `h`, `constantTerm U h` is the linear map that sends
  `φ` in `rationalInvariantFunctions s` to the function
  `e ↦ ∫_{N(K) \ N(𝔸_K)} φ (u e) du`, with `u` the lifted radical `U.lift h`: the integral of the
  integrand against the normalized Haar probability measure `matrixQuotientHaar K a b` on the
  compact group of matrices over `𝔸_K / K`. Constant terms need multiplication on `E` to be
  continuous and `CompactSpace (AdeleQuotient K)`, as in the Library's constant terms on `GL_n`.
  `constantTerm_apply` unfolds the definition. Under the central finite-exponent kernel
  hypotheses, `constantTerm_congr` shows that the constant term does not depend on the family.
- `IsCuspidal U φ` says that `constantTerm U h φ` vanishes identically for every block shape
  `h : a + b = r` with `a` and `b` positive. `cuspidalFunctions U` is the subspace of cuspidal
  functions in `rationalInvariantFunctions s`.

## Comparison with `GL_r(𝔸_K)`

For `E = GL_r(𝔸_K)`, the identity projection and the rational embedding,
`UnipotentLiftFamily.identity K r` is the family of block unipotent homomorphisms
`adelicBlockUnipotentHom K r h`, which sends `X` to `blockUnipotent h X`.
`ofContinuousRationalFunction` regards a function in the Library's space
`ContinuousRationalFunctions K r` as an element of `rationalInvariantFunctions`. Then

- `constantTerm_identity`: the constant term along this family is the Library's
  `Langlands.Automorphic.constantTerm`;
- `isCuspidal_identity_iff`: cuspidality for this family is the Library's
  `Langlands.Automorphic.IsCuspidal`.

## Maximal parabolic subgroups

Cogdell's Definition 2.5 requires the integrals along the unipotent radicals of all proper
parabolic subgroups to vanish. For linear `GL_n` he reduces this on the next page to the standard
maximal block parabolic subgroups: every parabolic subgroup is rationally conjugate to a standard
one, and at least one standard maximal unipotent radical occurs as a normal subgroup of any
other standard unipotent radical. In detail (this argument is not spelled out by Cogdell), every
proper standard parabolic subgroup `Q` lies in a standard maximal parabolic subgroup `P` whose
unipotent radical is a normal subgroup of the unipotent radical of `Q`. One can choose `P` by
coarsening the ordered block partition of `Q` to two blocks: then `P` contains `Q`, so the
unipotent radical of `P` is contained in that of `Q`, and it is normal there because it is
normal in `P`. The Library's `Langlands.Automorphic.IsCuspidal` for `GL_n`
and `IsCuspidal` here impose the maximal-parabolic condition. For covers this module does not
prove that the maximal-parabolic condition implies the vanishing of the constant terms along all
proper parabolic subgroups, and it defines no lifts or constant terms along non-maximal
parabolic subgroups.

## Sources and provenance

- J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL_n*, Fields
  Institute lectures (2003), registered source `cogdell-2003-fields-lectures-www`:
  - Lecture 2, §5, Definition 2.5, printed p. 19 (PDF p. 23): a cusp form on `GL_n(𝔸)` has
    vanishing integrals `∫_{U(k)\U(𝔸)} φ(ug) du` along the unipotent radicals of all proper
    parabolic subgroups;
  - printed p. 20 (PDF p. 24): reduction to standard maximal parabolic subgroups for `GL_n`,
    whose unipotent radicals are the `n₁ × n₂` matrices;
  - Lecture 2, printed p. 16 (PDF p. 20): restriction to number fields.
- S. Takeda, “Remarks on metaplectic tensor products for covers of GL_r,” Pacific J. Math. 290
  (2017), 199–230, registered source `takeda-2017-remarks-metaplectic-tensor-products`:
  - §2, the global metaplectic cover, printed p. 203 (PDF p. 6): the rational points `GL_r(F)`
    split in the cover and are identified with a subgroup through the splitting (the field
    `comp_rational` of a lift family);
  - proof of Proposition 3.14, printed p. 214 (PDF p. 17): on the covers, the unipotent radical
    `N(𝔸)` is viewed in the cover through its splitting, and constant terms are integrals over
    `N(F)\N(𝔸)`;
  - Notation, printed p. 201 (PDF p. 4): `F` is a number field.

PDF page numbers count from one. The rigidity of unipotent lifts and the agreement with the
rational lift are derived here from the divisibility of vector spaces over `K`. The integrals
follow the Library's constant terms on `GL_n` in `Langlands.Automorphic.ConstantTerm`, with `φ`
composed with the lifted radical.
