# Cocycle restriction to a consecutive block

The theorem `blsBlockRestriction` proves `BLSBlockRestrictionStatement`.

**Scope.** \(F\) is a field and \(A\) a commutative group, both in one universe. A natural
number \(n\) satisfies \(x^n=1\) for every \(x\in A\) and \(n\neq0\) in \(F\). The kernels of
the type A Steinberg projections in ranks \(r\) and \(s\) are central. The coefficient maps
\(\rho\) and \(\rho'\) from these kernels to \(A\) send every torus defect at \((x,y)\) to
\(H(x,y)^{-1}\). Here \(H\colon F^\times\times F^\times\to A\) is bilinear and skew, meaning
\(H(x,y)H(y,x)=1\). The torus-defect quotient projection in rank \(r\) is injective.
\(c\in\mathbb Z\) is the determinant twist exponent, the same in the two ranks.

The hypothesis \(0<r\) excludes rank zero. Write the block size as \(r+1\). Let \(I\) be
the interval embedding of \(\{0,\dots,r\}\) onto the positions \(a,\dots,a+r\) of
\(\{0,\dots,s-1\}\). Let \(J\) be its extension that sends the final determinant coordinate
of \(\mathrm{SL}_{r+2}\) to the final coordinate of \(\mathrm{SL}_{s+1}\).

**The map of pushouts.** Each Steinberg kernel is central, so its coefficient map defines
the central pushout `steinbergPushoutCocycle`, an extension of the special linear group by
\(A\). Since \(A\) is killed by \(n\) and \(n\neq0\) in \(F\), the ambient pushout has
canonical power lifts of root elements. `coordinatePushoutMapData` uses these lifts to map
the small Steinberg group into the ambient pushout over `slCoordinateEmbedding J`. The two
coefficient maps take the same value \(H(x,y)^{-1}\) on corresponding torus defects under
\(J\). The small torus-quotient projection is injective, which identifies the small kernel
with the normal closure of the torus defects. Together with centrality of the small
kernel, this makes the map agree with \(\rho\) on the whole kernel. It therefore descends
to a homomorphism \(L\) from the small pushout to the large one that covers the insertion
and is the identity on \(A\).

**The section comparison.** The normalized Bruhat sections `powerBruhatLiftData` of the
two pushouts are defined because each pushout projection is surjective, its kernel is
central and killed by \(n\), and \(n\neq0\) in \(F\). In the large pushout, every simple-coroot defect at \((x,x)\)
is the central element \(z(x)=H(x,x)^{-1}\) (helper lemma `steinbergPushout_simpleDefect`).
The image under \(L\) of the last simple-coroot defect of the small pushout is the same
element. For \(g\in\mathrm{GL}_{r+1}(F)\), `determinantEmbedding_glCoordinateEmbedding`
rewrites the determinant embedding of the inserted element as the \(J\)-insertion of the
determinant embedding of \(g\). `intervalBruhatSection_eq` then shows that the
normalized Bruhat section of the large pushout at that element is \(\chi(g)\) times \(L\) of
the small section, where
\[
\chi(g)=\bigl(H(\det g,\det g)^{-1}\bigr)^{b},\qquad b=s-(a+r+1).
\]
The natural number \(b\) counts the positions strictly between the end of the block, at
\(a+r\), and the final determinant coordinate, at \(s\). Bilinearity and skewness of
\(H\) make \(x\mapsto H(x,x)^{-1}\) a character of \(F^\times\)
(`diagonalSymbolCharacter`), so \(\chi\) is a character of \(\mathrm{GL}_{r+1}(F)\)
(`intervalBruhatCorrection`).

**Cancelling the character.** The private lemma `cocycle_eq_of_sectionCharacter` is the
following general comparison. Let \(L\) be a homomorphism of central extensions that is
the identity on the coefficients, and suppose a section \(\sigma\) of the source and a
section \(\tau\) of the target satisfy \(\tau(j(f(x)))=\chi(x)\,L(\sigma(f(x)))\) for a
character \(\chi\). Then the cocycle of \(\tau\) on \((j(f(x)),j(f(y)))\) equals the cocycle
of \(\sigma\) on \((f(x),f(y))\). It is proved by expanding
\(\tau(j f x)\,\tau(j f y)\) in two ways, cancelling
\(\chi(x)\chi(y)=\chi(xy)\) and the central elements, and using that the coefficient
inclusion is injective. Applied with \(f\) the determinant embedding, it shows that the
untwisted section cocycles of the two pushouts agree on the pairs
\((\iota(jg),\iota(jh))\) and \((\iota g,\iota h)\), where \(\iota\) is the determinant
embedding into the special linear group of one rank higher.

**The twist.** By definition (`powerBruhatKPCocycle`), `steinbergKPCocycle` is that
section cocycle pulled back along the determinant embedding and multiplied by
`determinantTwist H (c + 1)`, the factor \(H(\det g,\det h)^{c+1}\). As
`powerBruhatKPCocycle_apply` records, one factor \(H(\det g,\det h)\) is the determinant
correction of Banks, Levy and Sepanski for the symbol \(H^{-1}\) (`blsPullbackCocycle`).
The power \(H(\det g,\det h)^{c}\) is the twist of Kazhdan and Patterson. The whole factor
is the same on the two sides because insertion preserves the determinant
(`glCoordinateEmbedding_determinant`).

**Sources.** The result is Banks, Levy and Sepanski, *Block-compatible metaplectic
cocycles*, J. reine angew. Math. 507 (1999), §3, Corollary 9, printed pp. 154–155 (PDF
pp. 24–25). It is stated here for the central Steinberg pushouts described under Scope,
with coefficients killed by an exponent \(n\) that is nonzero in \(F\), and combined with
the determinant twist of
Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §0.1, printed
p. 41 (PDF p. 8). Banks, Levy and Sepanski prove Corollary 9 by checking that the
restricted cocycle satisfies the characterizing properties (a)–(i) of their Theorem 7,
printed p. 153 (PDF p. 23), and invoking uniqueness. The Lean proof instead compares the
two normalized Bruhat sections directly and cancels the determinant character.
[Banks, Levy and Sepanski](https://doi.org/10.1515/crll.1999.507.131) ·
[Kazhdan and Patterson](https://doi.org/10.1007/BF02698770)

`blsBlockRestriction_of_finiteCoefficients` gives the same cocycle equality using the finite-exponent kernel character comparison. It requires the common torus-defect formula for the given Steinberg kernel characters.
