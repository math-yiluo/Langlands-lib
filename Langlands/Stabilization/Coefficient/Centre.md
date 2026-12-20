# The global kernel and relative Tamagawa factor of a dual centre

Let $F$ be a number field, $\Gamma=\operatorname{Gal}(\bar F/F)$, and
$M$ an integral $\Gamma$-module with open action kernel. For a complex
diagonalizable group $Z$ with character module $M$, the points used here are
$$
Z(\mathbb C)=\operatorname{Hom}(M,\mathbb C^\times),\qquad
(\sigma z)(m)=z(\rho(\sigma^{-1})m).
$$
In the application $Z=Z(\widehat G)$, the character module is the
cocharacter lattice modulo the integral coroot lattice as in
`Langlands.Endoscopy.DualCentreLattice`. Keeping torsion is essential. The
definitions extend to arbitrary abelian $M$ with open kernel.

## Two topologies

`centreRep ρ` uses $\mathbb Z$-linear maps into `Additive ℂˣ` with
trivial action on the target. This is the additive notation for the complex
points above. The open kernel fixes every map by precomposition, giving
`centreRep_smooth`. The coefficient group for continuous Galois cohomology
is discrete. `kerOne ρ hρ` is the actual subgroup
$$
\ker^1(F,Z)=\ker\left[H^1(\Gamma,Z)\longrightarrow
                  \prod_v H^1(\Gamma_v,Z)\right].
$$
It uses `Langlands.GaloisCohomology.absoluteSha` in degree one with
`PlaceEmbeddings.standard F`. Restriction is along the decomposition
homomorphism for each finite and each real completion. Complex places have
trivial absolute Galois group and impose no condition in degree one.
`absoluteSha_eq` gives independence of the embeddings.

For components, `Langlands.Endoscopy.LocalDuality.Components ρ` uses the
complex topology of pointwise evaluation on the multiplicatively written
fixed characters. The condition $z(\rho(\sigma)m)=z(m)$ for all $\sigma,m$
is equivalent to invariance for the displayed action by replacing $\sigma$
with its inverse.

## Normalization

`tauOne ρ hρ` is the rational expression
$$
\tau_1(G)=|\pi_0(Z(\widehat G)^\Gamma)|\,|\ker^1(F,Z(\widehat G))|^{-1}.
$$
This defines the dual expression for the **relative** Tamagawa number
$\tau(G)/\tau(G_{\rm sc})$. The module makes no comparison with volumes.
It uses `Nat.card` and division in $\mathbb Q$, both total in Lean. The
interpretation as a ratio of group orders requires finiteness of the two
groups, a separate mathematical assertion. No group order enters as input.

Kottwitz, *Stable trace formula, cuspidal tempered terms*, §3.4.1, printed
p. 621, and §5, (5.1.1), p. 625,
`kottwitz-1984-cuspidal-tempered-terms`, SHA-256
`d455f209214e1ffe160042d45456a441edced95587468b4dab118a81e10e3856`,
gives the localization kernel and the relative formula. Kottwitz, *Stable
trace formula: elliptic singular terms*, §9.4, p. 393 and the exact sequence
on p. 395, `kottwitz-1986-elliptic-singular-terms`, SHA-256
`149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`, uses
$\tau_1(G)\tau_1(H)^{-1}\lambda^{-1}$ for ordinary elliptic endoscopy.
