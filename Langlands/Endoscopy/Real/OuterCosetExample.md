# The projection from two signs to one

This is an internal example of the algebra of
[`OuterCosetStatement`](OuterCosetStatement.md), motivated by the order-two
quotient in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, pp. 196–197,
(5)–(6) (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
It uses abstract groups throughout.

Write \(D=\mathbb Z^\times=\{1,-1\}\). Let \(C=D^2\), \(A=D\) and
\(q(x,y)=y\). The section \(y\mapsto(1,y)\) witnesses surjectivity.
The kernel contains \((-1,1)\), where \(\eta\) takes the value \(-1\).
With signs viewed in the complex units, `first` is \((x,y)\mapsto x\) and
`both` is its twist by `sign`, hence \((x,y)\mapsto yx\).

Take \(G=D\) with trivial \(A\)-action and the trivial representation
on \(\mathbb C\). Define `matching` by
\(M(\rho)(g,a)=\rho(1,a)\operatorname{id}_{\mathbb C}\).
It restricts to the given representation since \(\rho(1,1)=1\).
On the section the inflated twist is \(\chi(a)\), which verifies
`matching_equivariant` by scalar associativity.

For `outer` equal to \(s=(1,-1)\), one has \(q(s^{-1})=-1\).
The example checks both columns of values in Lean.

| Extension | Character at \(s\) | Operator at \((1,-1)\) applied to \(1\) |
|---|---:|---:|
| `first` | 1 | 1 |
| `both` | −1 | −1 |

The last three Lean terms take the respective general propositions as
hypotheses. The first specializes simple transitivity to `first` and `both`.
The next two specialize `SameCosetEvaluations` at `outer`, first for the
explicit simultaneous twist and then for the two outputs of `matching`.
Thus the tests check the application of each statement including its group,
module and restriction data, without proving the general propositions.
