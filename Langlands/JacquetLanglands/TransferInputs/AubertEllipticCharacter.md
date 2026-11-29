# The Aubert operator on regular elliptic character values

Throughout, `p` is a prime, `F : PadicField p` is a p-adic field and
`T : F.TopologicalData` is a choice of topology and valuation making `F` a
nonarchimedean local field. `GL_n(F)` carries the topology of `T` and its
Borel σ-algebra.

## Vanishing on induced representations

`hasCharacterValue_normalizedParabolicInduction_zero_of_irreducible`: let `B`
be a block shape of `n` with at least two blocks and `σ` an irreducible smooth
representation of the standard Levi `B.Levi F`. Then the normalized parabolic
induction `(T.normalizedParabolicInductionFunctor B).obj σ` has character value
`0` at every regular elliptic element of `GL_n(F)`. Its admissibility is the
one obtained from finite length (`normalizedInductionK0_hasFiniteLength` and
`glFiniteLengthAdmissibility`).

`CuspidalSupport.irreducibleLeviAdmissibility` makes `σ` admissible. The
published theorem `properParabolicCharacterVanishing` then applies directly to
the actual normalized induction of `σ`: a regular elliptic element has no
conjugate in a proper standard parabolic.

## The alternating operator

`localValue_alternatingOperator`: for `n > 0`, a Haar measure `μ` on `GL_n(F)`,
a regular elliptic `g` and a virtual finite-length class `x`, suppose the exact
Grothendieck-group distribution character of `x` has local value `c` at `g`.
Then that of `Aubert.alternatingOperator n x` has local value `(-1)^(n-1) · c`
at `g`.

Local values are additive and commute with integer scaling: one intersects the
open neighbourhoods on which the defining integral formulas hold. The exact
finite-length Grothendieck group of a standard Levi is generated over the
integers by irreducible classes (`irreducibleGrothendieckStatement`). So the
vanishing above extends to every virtual class induced from a Levi with at
least two blocks. This is the private lemma
`localValue_normalizedInductionK0_zero`.

The unadjusted Aubert operator is the alternating sum over block shapes `B` of
`(-1)^(n - length B)` times normalized induction after normalized Jacquet
restriction (`Aubert.alternatingOperator_apply`). At a regular elliptic point
every term with at least two blocks has local value zero. Any shape other than
the one-block shape has at least two blocks. The one-block term is the identity
on the Grothendieck group (`Aubert.inductionJacquetK0_of_length_eq_one`) and
has coefficient `(-1)^(n-1)`. Adding the local values gives the formula.
