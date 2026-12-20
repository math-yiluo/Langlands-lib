# The assembled residual standard parameter

Let $Y$ be the residual standard L-parameter and suppose a basis exhibits
it as the sum of $Z_i\otimes\chi_i$, for a finite family of L-parameters
and continuous Weil characters. This is the input `Assembly`. In a refined
classical Levi the family includes the smaller residual parameter and
both members of each pair of GL blocks, including the conjugate dual in
the unitary case. The formulation allows arbitrary summands and characters,
so the smaller residual parameter can carry the trivial twist and opposite
blocks can carry reciprocal twists. Dimensions can vanish.

Write $B_i$ for the columns of the basis corresponding to the $i$th block.
`Assembly.columns` gives an equivalence $P\mapsto(PB_i)_i$ by multiplication
by the basis matrix and its inverse. The ordinary direct sum hypothesis is
$Y(x)B_i=B_i(\chi_i Z_i)(x)$. Applying it to $x^{-1}$ gives the action
on each family of columns. With the inducing block $X$ twisted by $\xi$,
`twisted_action` gives the result

$$
 \xi(w)\chi_i(w)^{-1} X(x)(PB_i) Z_i(x)^{-1},\qquad x=(w,d).
$$

Differentiating the direct sum hypothesis on the Deligne root subgroup
and using invariance of monodromy under scalar twists gives
$N_Y B_i=B_iN_{Z_i}$. Thus the mixed monodromy on these columns is
$N_X(PB_i)-(PB_i)N_{Z_i}$.

`Tower.assembled` applies the column equivalence to each value of an
equivariant function. The same action identity verifies covariance in
both directions. `assembled_action` shows that the resulting equivalence
commutes with right translation by the entire Langlands group. This
includes the norm graph and the Deligne root subgroup used in
`ReflectionArtin`. These formulas concern the rectangular grade. The
pure grade in `ReflectionInduction` and `ReflectionLevi` uses only the
inducing parameter, its sign and, in the unitary case, the coset choice.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7 pp. 25–26 and §6.5.1 Steps 1–3. The direct sum calculation is an
internal derivation for the parameters in the refined diagram. It presumes
the specified residual standard parameter and its block basis, with no
claim about realization by representations of the local group.
