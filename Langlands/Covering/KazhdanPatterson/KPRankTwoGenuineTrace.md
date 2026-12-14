# Mixed traces of a finite family of genuine tests

`KPTraceCoverData.IsGenuineTrace` describes a scalar function $T(f,l)$ of a
tuple of finite tests at $V$ and a mixed word outside $V$. Fix the rank-two
cover of twist zero and assume every place outside $V$ is tame. The tests
act by specified homomorphisms into the adelic cover with continuous orbits.
For some bounded operator $L$ commuting with those actions, each
$B(f)$ obtained by applying `kpDiscreteTestProduct` to $L$ must be trace
class with discrete, genuine range fixed by the outside lifted levels.

The outside Haar measures are chosen once. For a letter $(w,m,k)$,
`tameLetters` uses $m$ copies of the first standard test and $|k|$ copies of
the determinant test, starred for $k<0$. The standard tests use the chosen
uniformizer from the absolute value completion and the normalized tame
splitting. The function $T$ equals the trace of the word operator composed
with $B(f)$ on the right, multiplied by the product of $(\sqrt{q_w})^{-m}$
over the letters, using the residue cardinality of that completion.

`exists_genuineMoments` assumes this realization, commuting images at
distinct places, the indicated local topology hypotheses, and the local
power action `KPRankTwoTamePowerActionStatement`. The norm-preserving right
action admits an orthogonal family spanning its discrete part after closure.
`exists_tameDiscreteExpansion` gives a common family of genuine discrete
subspaces with outside principal embeddings and uniformly bounded Hermitian
trace parameters. This choice precedes the choice of finite models.

Given any admissible irreducible isotypic models on these subspaces,
`exists_kpDiscreteTraceWeight_factor` writes the compression weight on each
subspace as $a_i$ times the product of its finite character values, with
$a_i$ independent of $f$. Substitution gives summable weights and a `HasSum`
identity with value $T(f,l)$ for every word. The result requires no prior
choice of isotypic models in the operator realization.
