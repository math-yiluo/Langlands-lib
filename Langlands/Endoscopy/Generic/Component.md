# Detecting the generic member from nonidentity character values

`Langlands.Endoscopy.Generic.ComponentStatement` isolates the finite
inference of Appendix D.3. The finite group $S$ may be nonabelian. The
finite index type $I$ has more than one member. Each member $a$ has a
finite-dimensional irreducible complex representation $\rho_a$ of $S$.
An isomorphism $\rho_a\simeq\rho_b$ implies $a=b$. There is no surjectivity
assumption on this labeling.

For any predicate on $I$ write $c_a$ for its zero or one `indicator`.
`OffIdentity` with the trace pairing is precisely equation (†),

$$\sum_{a\in I}c_a\operatorname{tr}(\rho_a(x))=1
  \qquad(x\in S,\ x\ne 1).$$

The conclusion `Strong` says that exactly one index satisfies the predicate
and that its character is identically one. In D.3 the predicate is genericity
for the fixed Whittaker datum. The representation spaces can differ, and the
trace at the identity is their dimension, so one cannot simply count the
selected members by evaluating the sum at the identity. The size hypothesis
is essential for this implication. With one index, trivial group and empty
selection the equation is vacuous.

This file states the implication. Obtaining (†) from transfer of the regular
terms of character expansions is a different step.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
D.1 p. 180 (injectivity and Theorem D.1.2), D.3 pp. 182–183 (equation
(†) and the finite character argument).
