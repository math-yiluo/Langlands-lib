# A finite nilpotent cone for the split local character expansion

`Langlands.Endoscopy.SplitBC.SplitFiniteConeStatement` treats the split
symplectic or odd special orthogonal group $G$ of rank $n$ over a $p$-adic
field `K : PadicField.{0} p` with `TopologicalData`. Write $Y$ for its Lie
algebra with the module topology. Let $X$ be a split torus conjugate of
the unweighted opposite simple sum and $H$ its stabilizer. Use Borel
structures on $G,Y,H,H\backslash G$, measurable multiplication on $H$,
two-sided Haar measures on $G,H$ and a compatible quotient measure $\nu$.

For defining dimension $d$, `LowerNilpotent` means $d>0$ and $Z^{d-1}=0$.
Assume the set of such rational orbits is finite and that each such point
has a distribution satisfying `Generic.QuotientOrbital` for the given
measure on $G$. This includes compatibility with a two-sided stabilizer
Haar measure and integrability on every Schwartz–Bruhat test.

For any index type $I$ the statement supplies continuity of the adjoint
action and the distributions of a `CharacterGerm` on the nilpotent cone.
The regular terms have square homogeneity of dimension $2n^2$. The
distinguished one agrees with the orbital integral at $X$ using $\nu$,
and the other regular terms satisfy `OtherRegular` relative to $X$.
The lower terms satisfy `OtherNilpotent` relative to $X$ and have square
homogeneity in strictly smaller dimensions. `FiniteCone` gives a closed
cone covered by finitely many orbits, each carrying a term invariant
under $G$ whose support is the orbit closure.

This construction supplies the distributional input for the regular
coefficient comparison in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189. The existence of coefficients realizing the character
expansion near the identity is a separate assertion.
