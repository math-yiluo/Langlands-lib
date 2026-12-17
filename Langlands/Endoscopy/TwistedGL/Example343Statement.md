# Weyl permutations and exponents in the four-dimensional example

`Example343Statement` states the finite check for AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
Example 3.4.3, pp. 77–78. This file gives the numerical input and the
statement without its proof.

`Example343.shape` has blocks of sizes three and one. In each block,
`Example343.strings` takes one string of that length and multiplicity one.
These are the numerical data of $1\boxtimes S_3$ and $1\boxtimes S_1$.
The outer reversal satisfies the matching condition. Both refinements
have four singleton blocks. The order isomorphism in the statement
identifies their common slot type with the four indices in the table.
The entries in the table are exponents, so the integer lists in Lean are
twice these entries.

| Position | Exponents |
| --- | --- |
| First order | $(1,0,-1,0)$ |
| Second order | $(1,0,0,-1)$ |
| After internal reversal | $(-1,0,1,0)$ |
| Twisted first order | $(0,1,0,-1)$ |
| Twisted after internal reversal | $(0,-1,0,1)$ |

With one-based indices the first two permutations are $w_1=(13)$ and
$w_2=(34)$. Their twists are $(24)$ and $(12)$. `Example343.w` moves
the leading singleton of the reversed outer shape to the end, with image
list $(4,1,2,3)$. The top permutation $w'=(23)$ exchanges the two zero
exponents. The two composites $w\theta(w_1)\theta(w_2)$ and $w_1w_2w'$
agree as permutations. The dotted arrow of the example labels a singular
operator. An equality of permutations alone gives no value to that arrow.
