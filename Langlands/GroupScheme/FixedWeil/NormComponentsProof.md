# The norm of unrestricted characters

`Langlands.GroupScheme.FixedWeil.normComponents` proves `NormComponentsStatement` over any field $K$. Let $C$ be a finite commutative $K$-algebra and $X$ a finite free abelian group, both with an action of the finite group $W$. The proof works even when $|W|$ vanishes in $K$.

For a character $\chi:X\to (C\otimes_K A)^\times$, `orbitProduct` forms the norm
$$
N(\chi)(x)=\prod_{w\in W}(\rho(w)\otimes 1)\bigl(\chi(\tau(w^{-1})x)\bigr).
$$
Reindexing by left multiplication proves equivariance. The product commutes with specialization, and each factor equals $\chi(x)$ when $\chi$ is equivariant. Thus $N(z)=z^{|W|}$ for each fixed point $z$.

Every unit of $C\otimes_K K$ occurs together with the identity in an integral affine family. Choose a basis of $C$ and use `FiniteFreeAlgebraUnits.algebraicUniversalUnit`. Its parameter ring is a polynomial ring localized at the determinant of multiplication by the generic element. The determinant specializes to a unit at the identity, so it is nonzero and the localization is a domain. Swapping the tensor factors gives the required family in the convention of `FixedWeil`.

For any integer coordinate $e:X\to\mathbb Z$ and unit $u$, apply the norm to the character $x\mapsto u^{e(x)}$. Using the family above to vary $u$ gives a family of equivariant characters through this norm and the identity. Thus a homomorphism $\varphi$ constant on integral families kills each such norm. A basis of $X$ expresses every unrestricted character as a product of these coordinate characters. Since $N$ is multiplicative, $\varphi$ kills its image, in particular $z^{|W|}$.
