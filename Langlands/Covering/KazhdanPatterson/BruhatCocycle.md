# Bruhat factor cocycles and change of section

Let \(q:W\to G\) be a central extension, \(s\) a normalized section and
\(\rho:\ker(q)\to A\) a homomorphism to a commutative coefficient group.
`GroupExtensionPushout.Section.centralCocycle` applies \(\rho\) to the
factor \(s(g)s(h)s(gh)^{-1}\). Centrality makes conjugation on the kernel
trivial, so `Section.cocycle` supplies the normalized cocycle identity.
For the Bruhat section this construction is
`BruhatLiftData.factorCocycle`.

Using the factorizations \(u=u\cdot1\cdot1\) and \(m=1\cdot m\cdot1\)
shows that the section restricts to the supplied upper-unipotent lift
on upper-unipotent elements and to the monomial lift on monomial elements.

`twistedSectionCocycle` pulls the pushed-out cocycle back along
\(g\mapsto\operatorname{diag}(g,\det(g)^{-1})\) and multiplies it by the
determinant pairing to the supplied exponent. For two sections \(s,t\),
the cochain of `twistedSectionMapData` sends a matrix \(g\) to
\(\rho(s(x)t(x)^{-1})\), where \(x\) is its image in the special linear
group. Multiplying in kernel and section coordinates gives the cochain
identity, and the common determinant factor multiplies both sides by
the same value. `twistedSectionEquiv` fixes the quotient and the central
coefficients. The construction takes the central extension, section and
kernel map as inputs.

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*, §2,
Lemma 3 and the definition in Proposition 4, printed pp. 141–142
(PDF pp. 11–12), give the Bruhat section and its factor cocycle. Their §3, printed
p. 146 (PDF p. 16), uses the appended determinant embedding and takes
exponent \(-1\) for its symbol. Kazhdan and Patterson, *Metaplectic
forms*, §0.1, printed pp. 41 and 43 (PDF pp. 8 and 10), give the
determinant twist and the appended embeddings.
[Banks–Levy–Sepanski](https://doi.org/10.1515/crll.1999.507.131),
[Kazhdan–Patterson](https://doi.org/10.1007/BF02698770)
