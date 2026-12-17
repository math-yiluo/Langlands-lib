# Galois compatibility from matching monodromy

`Langlands.Ngo.Nonstandard.monodromyTori` proves
[`MonodromyToriStatement`](WeylMonodromy.md). Let $i$ and $j$ identify the
integral character lattices of the two data with the geometric characters
of the given commutative group schemes over $F$. Write
$f=\psi^*\colon X_{B,\mathbf Q}\to X_{A,\mathbf Q}$.

Take the isomorphism $E$ of semidirect products supplied by
[`weylMonodromy`](WeylMonodromyProof.md). For any
$\sigma\in\operatorname{Gal}(F^{\mathrm{sep}}/F)$, both $E(\pi(\sigma))$
and $\rho(\sigma)$ have Weyl coordinate $e(\pi(\sigma)_{W})$ and acting
group coordinate $\pi(\sigma)_{D}$. Extensionality in the semidirect product
therefore gives $\rho(\sigma)=E(\pi(\sigma))$.

The two `HasWeylMonodromy` hypotheses identify `latticeAction i σ` and
`latticeAction j σ` with the integral weight maps of the lifts at
$\pi(\sigma)$ and $\rho(\sigma)$. After these substitutions, the desired
identity on rational characters
$$
  (i^{-1}\sigma i)_{\mathbf Q}\, f = f\, (j^{-1}\sigma j)_{\mathbf Q}
$$
is the square for $E$ at $\pi(\sigma)$. This proves
[`CompatibleTori`](TorusRealization.md) for the given coordinates.
The argument uses the supplied descriptions of the Galois actions and
requires no torus hypothesis or integral identification between the two lattices.
