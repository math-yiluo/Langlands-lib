# Harris stalk weights from a filtered Tate comparison

For operators $T,H$ on a vector space over a field with a map to $\mathbb C$,
`HasFilteredTateComparison` asks for a positive power $T^d$ that preserves
$\ker(H-1)$, with the following description. An embedding $e$ identifies a
space $Y$ with this kernel and intertwines an operator $U$ on $Y$ with $T^d$.
A map $i$ into $Y$ has $\operatorname{im}(ei)=\operatorname{im}(H-1)$.
After extension to the complex numbers, $U$ is semisimple, its $Q^d$-eigenspace
is the image of the extended $i$, it has no eigenvalue one, and all its other
eigenvalues are Weil numbers of weight one for $Q^d$. This packages the
filtration and weight hypotheses of the Tate frame criterion.

`cmHarrisCoefficientPoint_hasWeilEigenvalues_of_filtered` considers two
automorphisms fixing the same algebraically closed point in characteristic
zero. Take $T,H$ to be their inverse prime Tate monodromies. Suppose the
comparison holds for every complex embedding of the Tate scalar field and
the inverse twist exponents are $Q>1$ and $1$, respectively. Assume also that
the second automorphism acts trivially on the coefficient section diagram.
For a representation of rational scalar weight $w$, every complex eigenvalue
of the first pullback on the coefficient limit at the chosen coefficient place
is a Weil number of weight $w$ for $Q$.

The local similitudes intertwining these actions come from the same frame.
`cmHarrisCoefficientPointTateIntertwiner_multiplier` applies the Weil pairing
calculation to the adelic translate defining each intertwiner. Thus their
multipliers are $Q$ and $1$. Trivial pullback puts the second similitude in
the kernel of the representation. Restrict the given complex embedding from
the coefficient completion to the Tate field via the inverse scalar comparison.
The intertwiner preserves eigenvalues after complex scalar extension, so
`isWeilNumber_of_filteredTateFrame_equiv` applies with the semilinearity of
the local frame and the assumed filtration.
