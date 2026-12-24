# Weyl containment and the two maximal folded Levi types in type A₃

Arthur, *A stable trace formula III*, pp. 23–26, motivates the following
question about the Levi reduction in Lemma 2.3. If at a cuspidal place the
local Levi of type $L$ contains a conjugate of the local Levi of type $M$,
can we infer the analogous global containment just by comparing apartments
and the global relative ranks? This internal calculation isolates a problem
with such an argument when the rank of $M$ increases. It concerns Weyl
orbits of linear subspaces only. It makes no assertion about the values of
the distributions in the lemma.

Use the diagonal coordinates for the quadratic unitary diagram action in
four variables. In these coordinates reversing the diagonal and inverting
the entries acts on exponents by $x_i\mapsto -x_{3-i}$, with indices
starting at zero. `fixed` imposes its fixed-point equations. `reduced`
models the apartment modulo scalars by trace-zero vectors.
`trace_zero_representative` proves existence and uniqueness by subtracting
the mean. Reversal with negation preserves this model. A block centre is
cut out by equalities inside its blocks, the root walls `wall i j`.
For $M$ use blocks $(1,2,1)$ and for $L$ use $(2,2)$. The resulting spaces
are `middle` and `pairs` respectively. Containment of Levis corresponds to
the reverse direction for their central spaces. `embeds A B` tests whether
a single permutation sends all of $A$ into $B$.

`ranks` uses three explicit linear equivalences. With trivial diagram
action the spaces are $(a,b,b,-a-2b)$ and $(a,a,-a,-a)$, of dimensions two
and one. With the full action the first becomes $(a,0,0,-a)$ and the second
is unchanged. Thus the two fixed spaces have equal dimension and even the
rank of $L$ is preserved on passing to the split model.

`split_embedding` sends `pairs` into `middle` by swapping coordinates zero
and two. `no_fixed_embedding` excludes every permutation between the fixed
spaces in that direction. The image of $(1,1,-1,-1)$ would have to have a
zero coordinate. In particular the exclusion holds for any subgroup of
permutations preserving the diagram action. A reflection criterion using
rank preservation for $M$, as in `LeviChamberLocalization`, avoids this
example. The calculation itself does not construct places or group schemes.
