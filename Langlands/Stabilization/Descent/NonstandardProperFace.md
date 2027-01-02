# Induction at the ambient places for corresponding proper Levi faces

`NonstandardProperFaceStatement` combines the restriction, lattice and
covering arguments of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.9.3–5, pp. 925–930. It makes explicit the
passage of the hypotheses on places in VI.5.6, p. 699, and uses the
strict step of VI.5.8, pp. 703–704. The coefficient convention is that
of vol. 1, III.6.4, p. 384.

Let $U$ be a nonstandard triple on $(C,D)$ over a number field. Fix
standard Levi faces $X,Y$ with based simply connected derived covers
$A,B$, respectively. Their prime bounds satisfy
$N(A)\le N(C)$ and $N(B)\le N(D)$, with $N$ as in `NonstandardPlaces`
(Waldspurger, *L'endoscopie tordue n'est pas si tordue*, §4.3, p. 48).
For every restriction $T$ of $U$ to these covers and every set $V$ good
for $U$, the set $V$ is good for $T$ exactly when both covers are
unramified outside $V$.

The signed root sets correspond exactly when there exists a
`RestrictedPair`. This consists of a finite common action on the ambient
systems, a Levi pair on those face images, a simple coroot matching with
enumerated orbits, a clearing of the factors, and the restriction on
those same derived covers. Write $c$ for its fixed-lattice coefficient.

For every such choice suppose the simple components of $D$ form one
Galois orbit, $X$ is proper, and the ambient Cartan matrices differ
under the matching. Then some orbit is omitted by the Levi, the cleared
dual centre coefficient equals $c$, and the restriction has strictly
smaller induction bound than $U$.

Assume correspondence below the bound of $U$ in the chosen family of
presentations. At any $V$ good for $U$ with the two covers unramified
outside $V$, `Compares` gives correspondence on their restriction.
For Levi measures with the ambient Galois actions and a measure preserving
identification of real spaces intertwining the projections, it also gives

$$
\tau'(M_2)/\tau'(M_1)=c.
$$

Let $J$ be a linear map between spaces containing Levi distributions
$x,y$. Suppose the two maps from the nilpotent tensors of the restricted
presentation commute with transport and $J$. Assume they send every
realizing tensor on the respective sides to $\tau'(M_1)^{-1}x$ and
$\tau'(M_2)^{-1}y$, as in VII.4.6, p. 809, with unit modified numbers on
the covers. The conclusion gives the `Cover` data of
`NonstandardReduction` and $c\,J(x)=y$. Construction of these maps,
their pushforward identities and unramifiedness remain separate inputs.
