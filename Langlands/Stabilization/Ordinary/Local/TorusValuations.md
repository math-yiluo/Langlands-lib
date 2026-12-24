# Cocharacter valuations outside the split places

Arthur, *A stable trace formula III*, §8, pp. 117–118, restricts the
identity (8.2) in Lemma 8.1 to rational points bounded at the places of
$W(E,V)$ outside $V$. Over a splitting field the finite-place valuation
of a point can be computed on each multiplicative coordinate. The
following tensor calculation describes how to retain all these valuations
in an approximation argument.

Let $E/F$ be a Galois extension of number fields and $D$ a module over
the lifted integers with an action of $G=\operatorname{Gal}(E/F)$. Here
$V$ records the finite places downstairs to be excluded. `TorusNorm.Outside`
selects finite places $w$ of $E$ above a place outside $V$ that does not
split completely in $E$. `TorusNorm.exponent` uses the convention of
`IdeleSUnits.ideleExponent`, the exponent of the multiplicative valuation.
`TorusNorm.valuation` sends $x\otimes d$ to that exponent of $x$ at $w$
times $d$. On $(J_E\otimes D)^G$, `TorusNorm.outsideValues` collects
these values over all selected $w$.

`TorusValuationsStatement` has three conclusions.

* For fixed $d$, the entire tuple of values of the group norm of
  $x\otimes d$ is locally constant in the idèle $x$. In particular it
  can be used as a discrete coordinate even when the index set is infinite.
* For any finite set $S$ upstairs, this tuple vanishes if $x$ satisfies
  `TorusNorm.away V S`.
* The valuation tuple vanishes on invariant tensors inserted at any
  `FullPlace` above a place in $V$.

These are the properties needed of the boundedness coordinate in the
idèle norm argument. The statement concerns the tensor model and leaves
the identification with points of a given algebraic torus separate.
