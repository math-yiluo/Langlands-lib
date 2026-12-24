# Central characters of local traces and real height twists

Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3, p. 57,
uses the unitarity of the central character of $\pi_v$ and the
temperedness of elliptic terms of unitary central character. The
following calculations explain the first assertion for admissible
irreducible representations and the second for positive real twists
of terms already known to be tempered with unitary central character.
They do not classify elliptic virtual characters.

`centralTranslation` is $L_z f(g)=f(z^{-1}g)$ for $z$ in the full
centre. The integrated Hecke action satisfies
$\pi(L_z f)=\pi(z)\pi(f)$ for left invariant measure. If the centre acts
by $\omega$, the finite-rank trace of $\pi(L_z f)A$ is therefore
$\omega(z)$ times the trace of $\pi(f)A$. This proves
`twistedDistribution_mem_centralSpace` for any endomorphism $A$.
For $A=1$, `distribution_unitary` uses
`Langlands.unitarizableCentralCharacter` to supply $\omega$ of norm
one from admissibility, irreducibility and an invariant positive form.

For an additive real functional $\ell$ on the height group,
`realHeightTwist` multiplies tests by $e^{\ell(H(g))}$, using the
homomorphism $H$ in the height chart. The affine origin would introduce
a constant factor and is excluded. Direct evaluation shows that
precomposition with this multiplier changes $\omega(z)$ to
$e^{\ell(H(z))}\omega(z)$.

`realHeightTwist_eq_of_unitary` assumes both central characters have
norm one and that for each $g$ there are $n>0$ and a central $z$ with
$nH(g)=H(z)$. For a nonzero twisted distribution, the two descriptions
of its central eigenvalues agree. Taking absolute values gives
$\ell(H(z))=0$ and hence $n\ell(H(g))=0$. The multiplier is thus
identically one. If the twisted distribution is zero, twisting by
$-\ell$ recovers the original distribution, which is also zero.
