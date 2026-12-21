# Verdier duality and mixedness on separated schemes

`mixedDual` proves `MixedDualStatement`. This proof of stability in the
setting of Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52
(1980), Theorem 6.1.2 and Corollary 6.1.11, pp. 243–246, proceeds through
Verdier duality on projective space.

Throughout, the schemes are separated and of finite type over a finite
field $k$. Fix a prime $\ell$ invertible in $k$ and an embedding
$\iota:\overline{\mathbf Q}_\ell\to\mathbf C$. A Weil complex is mixed here if it
admits a real upper weight bound with respect to $\iota$. The proof gives
no particular upper bound for the dual.

First suppose $X$ immerses in $Y$, where duals of mixed complexes are
mixed. Factor the immersion through its scheme-theoretic image as an open
immersion $j$ followed by a closed immersion $i$. If $K$ on $X$ is mixed,
then $B=Rj_!K$ and $Ri_!B$ are mixed by `weilMixed`. The dual of $Ri_!B$
is mixed by hypothesis and is isomorphic to $Ri_*DB$. Since $i$ is finite,
`finiteWeightDetection` gives mixedness of $DB$. The open comparison in
`projectiveMixedDual` now gives mixedness of $DK$ near each point of $X$,
so `mixedLocality` gives mixedness on $X$.

An affine scheme of finite type over the field admits an immersion into
projective space. For the latter, `projectiveMixedDual` applies over the
one-point base, so the open containing the generic point is the whole
base. This proves the assertion on affines. On a general separated scheme
of finite type, restrict to an affine open around each point. Pullback
preserves mixedness and open restriction commutes with Verdier duality.
Locality gives the result on the whole scheme, and biduality gives the
converse.

For a separated finite type morphism $f:X\to Y$, `weilMixed` gives
preservation by $Rf_!$ and `finiteWeightDetection` gives preservation by
$f^*$. If $K$ is mixed, then $Rf_!D_XK$ is mixed. The comparison
$D_Y Rf_*K\simeq Rf_!D_XK$ and reflection by $D_Y$ give mixedness of
$Rf_*K$. For mixed $L$ on $Y$, preservation by each functor on the
right of $f^!L\simeq D_X f^*D_YL$ gives the remaining assertion for
the right adjoint of $Rf_!$.
