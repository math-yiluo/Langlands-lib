# The exceptional representation and its Borel Jacquet module

`KPExceptionalImageStatement` gives Kazhdan–Patterson Theorem I.2.9(a),
(b) and (e) for the actual parameter-\(c\) cover of \(\mathrm{GL}_r(F)\),
where \(r,n\geq 1\), \(F\) is nonarchimedean local and contains a primitive
\(n\)-th root of unity, and \(n\) is nonzero in \(F\). The statement takes the
arithmetic Hilbert symbol \(H\) or its inverse, the centrality of the
Steinberg kernel for \(\mathrm{SL}_{r+1}(F)\), and the homomorphism from that
kernel to \(\mu_n(F)\) with root defects \(H(x,y)^{-1}\). It forms
`steinbergKPCocycle` with the parameter \(c\) and uses the diagonal formula
from `steinbergKPCocycle_diagonal` and the Hilbert-symbol interchange law.
The coefficient exponent follows from membership in \(\mu_n(F)\).
`steinbergKPCocycle_equiv` compares the extension to `kpPullbackCocycle` for
the same pushout and parameter. A supplied open local splitting equips the
cover with the topology from Proposition 0.1.2 and p. 43.

## Inducing datum and image

Let \(P\) be a continuous inducing character on a maximal abelian subgroup
of the covered torus with the specified faithful coefficient action. Its
restriction \(\omega\) to the centre is exceptional if
\(\omega_{ij}^n=|\cdot|_F\) at every positive simple root \(j=i+1\). This is
`IsKPExceptionalCharacter`, with the normalized root power pullback.
The longest Weyl element \(w_0\) is the order reversal on the rank indices.
Take a lift \(g\) of its permutation matrix and Haar measure on its lifted
inversion subgroup with its Borel subspace topology. Write \(Q\) for the
Weyl pullback of \(P\) by that lift.

The proposition asserts existence of an intertwiner from the principal
series of \(P\) to that of \(Q\) with the absolutely convergent scalar
formula `HasKPIntertwiningIntegral`. The exceptional condition lies in the
convergence chamber for the longest element. For an arbitrary realizing map
\(I\), `kpPrincipalSeriesIntertwinerImage` takes its actual invariant image
in the target smooth representation. Its injection into the target gives
the same genuine coefficient action. This object realizes the source's
\(V_0(\omega')\). Changing the Haar scale or the lift scales the integral by
a nonzero number and gives the same image.

## Three assertions about the image

1. It is the irreducible socle of the principal series of \(Q\). All
   irreducible subrepresentations have the same image in that series.
2. It is the irreducible cosocle of the principal series of \(P\). All
   irreducible quotient maps have the same kernel. The source's proof of
   (b) uses the one-dimensional space of intertwiners into the appropriate
   Weyl-twisted series and factors the longest intertwiner through the chosen
   irreducible quotient, giving this kernel description.
3. The normalized Borel Jacquet module of the image is isomorphic to the
   genuine torus representation induced from \(Q\). The source uses
   unnormalized coinvariants \(\varphi_0\) and writes the torus character in
   (e) as the Weyl-twisted inducing character times \(\mu=\delta_B^{1/2}\).
   The inverse half modulus in `kpNormalizedJacquet` cancels this factor.
   The isomorphism is in the genuine smooth torus category.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See Theorem I.2.9(a), (b) and (e), pp. 72–73 (PDF pp. 39–40),
for the image, its constituents and periodicity, and the paragraph before
it on p. 71 (PDF p. 38) for the exceptional condition. See §I.1,
pp. 57–59 (PDF pp. 24–26), and Proposition I.2.1, p. 61 (PDF p. 28),
for the induction, half modulus and coinvariant conventions. Proposition
I.2.3(b), p. 63 (PDF p. 30), gives the convergence region. The cover and
its topology are specified in §0.1, pp. 38–43 (PDF pp. 5–10).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
