# Compact comparison under endoscopic transfer

`EndoscopicComparisonStatement` gives the reindexing and subtraction steps of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.3, pp. 1188–1190, and X.4.4, pp. 1191–1193. Fix the height $X$, a stable
inducing representation and a contour $\lambda+i\mathcal A_{\tilde M}^*$ on
which the characters are defined. All equalities are evaluated on one compact
orbital class $f$. The same identities apply for each such choice.

## Coefficients and tests

In X.4.4 the datum $M'$ need only be elliptic relevant for $\tilde M$.
Fix its transfer normalization, including the auxiliary central character on
$M'_1$ when necessary. Write $T=Z(\hat M)^{\Gamma_F,\hat\theta}$, in the
coordinates `Translates.centre`. In these coordinates the fixed centres of
$\tilde G$ and $\tilde L$, intersected with $T$, give $A\le B_L$. Factor out
$\hat s_{M'}$ from the translate. Use the finite elliptic supports in $T/A$
and $T/B_L$ and the quotient projections $s\mapsto p_Ls$. These supports,
their compatibility and the assignments of elliptic data are inputs. The
formulas hold for any such assignments. `Elliptic.weight` uses `iLevi` in
ambient-first order, with the finite nonzero barred centre orders of the
matrix data. Thus for $t=p_Ls$ the first assertion is
$$
 i_{M'}(G,G'(s))=i_{M'}(L,L'(t))\,i_{L'(t)}(G,G'(s)).
$$
Abbreviate the three factors by $a_s,b_{Lt},d_{Lst}$, respectively.

`Spectrum` uses `CharacterMaps` on a finite system of Levi spaces with the
endoscopic spaces included. The single-group trace formula supplies the
non-invariant Fourier coefficients $J$ and the Levi maps of X.4.2.
`SI` and `cSI` use `invariant` and `compactInvariant` and then the recursive
subtraction `StableSystem.subtract` on almost compact and compact classes,
respectively. The latter uses $J$ restricted by the inclusions, as in
`CompactSpectralStatement`. The two systems are to describe the same spaces
and inducing data. No identification between independently chosen systems is
needed for the finite identities. `TransferLift` uses representatives whose
stable projections satisfy `Matching.IsTransfer` of the simultaneous
transfer theory of I.4.11. Measures are in the Haar frames of `Tests`.
The assignments of nodes and representatives are explicit inputs. The
formulas use these very representatives, allowing the identity transfer on
ordinary classes before proving stability.

Write $x_L={}^c\theta_L^G(f)$, $y_{Lt}$ for its transferred representative,
$z_{Lst}$ for the representative of
${}^c(S\theta)^{G'(s)}_{L'(t)}(f^{G'(s)})$ at $t=p_Ls$, and $S_{Lt}$ for
`SI` there. `ComparisonMaps.theta` supplies the smaller theta maps from the
local geometric theory of VIII–IX. Only the values $z_{Ls,p_Ls}$ are used.
`Expands` is the lower comparison
${}^c(SI)^{G'(s)}(f^{G'(s)})=\sum_L S_{L,p_Ls}(z_{Ls,p_Ls})$.
`thetaE` forms $F_{Lt}=\sum_{p_Ls=t}d_{Lst}z_{Lst}$.
`Compatible` requires stability of $S_{Lt}$ and equality of the stable
images of $F_{Lt}$ and $y_{Lt}$. The latter is the geometric input of
X.4.3(4) and p. 1192 from the stabilization of compact theta in VIII–IX.
The statement isolates its consequence for characters. It does not prove
that geometric input or construct the single-group spectral data.

## Inner twist

Take the quasi-split inner case with trivial character and $s_0=1$. The
identity translates have the same barred centre order as $M'$, giving
$b_{L1}=1$. Use `Expands` only off $s_0$ and `Compatible` only off $t=1$.
Assume the recursions of X.4.2 for $\theta$ and the ordinary invariant
character, and impose X.4.3(1) at $x_L$,
$$
 S_{L1}(y_{L1})=I_M^L(x_L)-\sum_{t\ne1} b_{Lt} S_{Lt}(y_{Lt}).
$$
Then `innerCompact` of X.4.3(2) and `innerTheta` of p. 1188 satisfy
$$
 {}^c I_M^G(f)-\sum_{s\ne1}a_s\,{}^c(SI)^{G'(s)}(f^{G'(s)})
 =\sum_L S_{L1}\Big(y_{L1}-\sum_{s\ne1,\ p_Ls=1}d_{Ls1}z_{Ls1}\Big).
$$
This comparison needs no stability assumption on $S_{G1}$.

## Endoscopic comparison

`invariantE` is X.4.4(1) for $L$, including $L=G$, and `compactE` is (2).
With `Expands` for all $s$, the latter equals
$\sum_{L,t} b_{Lt} S_{Lt}(F_{Lt})$. Here the character applied to $F$ is
ordinary stable, as in the lemma and X.4.3. This reads the extra compact
superscript in the intermediate display on p. 1192 according to the
expansion on p. 1189. If `Compatible` holds for $L\ne M$, as provided by
the first two geometric hypotheses of X.3.5 in the application, and $M$ has
just its base translate $t_0$ with datum $M'$, the result is
$$
 {}^c I_{M'}^{G,\mathcal E}(f)=\sum_L I_{M'}^{L,\mathcal E}(x_L)
   +S_{Mt_0}(F_{Mt_0}-y_{Mt_0}).
$$
At the bottom this character is the trace on $M'$ in the usual diagonal
normalization. The correction retains both terms before any geometric
comparison at $M$.
