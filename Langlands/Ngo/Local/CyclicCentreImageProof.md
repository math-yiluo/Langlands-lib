# Proof of the cyclic centre image comparison

`cyclicCentreImage` proves `CyclicCentreImageStatement`, the lattice
calculation relating the auxiliary quotient and centre description in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.9.6–7, pp. 52–53.

## Boundary and quotient

Write $s$ for the generator of the image on characters and $s^*$ for
its transpose on cocharacters. For a cyclic action the subgroup generated
by all differences equals the image of the single generator difference.
Indeed the elements whose differences all belong to the latter image
form a subgroup containing the generator. On cocharacters we apply this
argument with the inverse generator to get the difference $s^*-1$.
The auxiliary Weyl equivalence carries the generator to a generator.

If the class of $y$ maps to zero, its image is $(s_1^*-1)b$ for some
auxiliary cocharacter $b$. Projecting $b$ to the quotient torus gives a
cocharacter with boundary $[y]$ by `boundary_quotientCochar`. Conversely
the image of a boundary is represented by precisely such a difference.
This proves `coinvariantMap_ker`. The first isomorphism theorem now gives
the claimed quotient with the required formula on representatives.

## Pairing on torsion

Put $N=\sum_{i=0}^{n-1}s^i$ and $W=-\sum_{i=0}^{n-1}i s^i$. Regard $y$
as an integer functional on characters using the perfect pairing. By
`cyclicSum_zero_iff`, $[x]$ is torsion exactly when $Nx=0$. By
`cyclic_leading_ker`, $[y]=0$ exactly when $yN=0$ and
$\zeta^{yWx}=1$ for all $x\in\ker N$. In particular $[y]$ is torsion
exactly when $yN=0$. One direction uses torsion-freeness of the integers,
and for the converse $ny$ satisfies both vanishing conditions.

For these torsion classes the expression $\zeta^{yWx}$ is independent
of $y$ by the zero criterion and independent of $x$ by `cyclic_leading_act`
and $yN=0$. Choosing representatives and applying additivity in each
argument therefore gives a homomorphism to characters. The same zero
criterion gives injectivity. For surjectivity `imageDual` extends a
character from the torsion subgroup to all character coinvariants over
the algebraically closed field. Pull it back to the lattice and use
`cyclic_leading_surjective` with zero valuation. The resulting functional
has $yN=0$ and gives the prescribed values on $\ker N$. The formula on
representatives also forces uniqueness of the isomorphism.

## Comparison with the centre

Restriction $r:Q\times X\to X$ commutes with the Weyl generator and
thus with $N$ and $W$. The second projection of $N_1(q,x)$ is $nx$.
Consequently $r(\ker N_1)=Q\cap\ker N$. In fact the second coordinate
of every element of $\ker N_1$ vanishes, and a character in this
intersection lifts with second coordinate zero. The pullback description
of the auxiliary lattice shows that the norm of this lift vanishes.

Apply the cocharacter zero criterion to the image of $y$. Since $r$ is
surjective the valuation condition is again $yN=0$. The other condition
is that the character of $[y]$ kill the classes of $Q\cap\ker N$.
These classes are exactly the kernel of `restrictCentreTorsion`, by the
quotient description of restriction to the centre. A second application
of `imageDual` identifies their annihilator with the image of characters
of $(X/Q)_{\rm tors}$, as required.
