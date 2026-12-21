# Signed Galois sets and cover data

The definitions follow T. Kaletha, *On L-embeddings and double covers of tori over local fields*, Amer. J. Math. 148 (2026), §2 (p. 1235), §3.1 through Definition 3.1.1 (pp. 1236–1237), §3.2 before Definition 3.2.1 (pp. 1240–1241), and §3.3 before Remark 3.3.1 (p. 1241). The source is `kaletha-tori-double-covers-2026`, SHA-256 `7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

## Indices and characters

`AdmissibleSet Γ R` uses a permutation action on the finite set $R$ together with a commuting fixed-point-free involution $a\mapsto -a$. `Orbit` takes the quotient by both actions. `Symmetric a` means that $-a$ belongs to the Galois orbit of $a$. A `Gauge` selects a positive subset containing exactly one member of each pair $\{a,-a\}$.

For a torus $T/F$ take $K$ to be a common Galois splitting field for the torus and the finite set, as in §3.3. One can also use a separable closure with an action factoring through a finite Galois quotient. `CoverDatum F K T R` takes $\Gamma=\operatorname{Aut}(K/F)$ and adds an equivariant label in the actual character lattice of $T_K$ with $\overline{-a}=-\bar a$. The definition works algebraically even for general field extensions and commutative group schemes. The action on the indices determines `fieldUnits` and `pairUnits`, the units fixed by the stabilizers of $a$ and $\{a,-a\}$ respectively. The labels may repeat and may vanish. `value a` is $\gamma\mapsto\bar a(\gamma)$, using `TransferFactor.pointValues` on actual rational points.

`IsCharacterFamily` requires multiplicativity on $F_a^\times$, Galois equivariance and inversion under sign. For symmetric $a$, `IsChi` also requires the restriction to $F_{\pm a}^\times$ to be $+1$ on norms and $-1$ elsewhere. `IsNorm` uses $y\sigma(y)$ with $y\in F_a^\times$ and $\sigma a=-a$. `IsZeta` replaces this restriction by the trivial character. For either family `IsContinuous` imposes continuity on each $F_a^\times$ in the subspace topology from $K^\times$. This convention uses a topology on $K$ inducing the local field topologies in applications.

## Absolute roots

`CoverDatum.ofRoots` constructs the datum for a maximal torus in a connected reductive group using `TransferFactor.rootFinset_isGaloisRootSet`. The split character lattice is free over $\mathbb Z$, so $-a=a$ would give $a=0$, excluded by the root-set theorem.

`AdmissibleRootsStatement` states the comparison obtained by restricting the functions of `Langlands.Endoscopy.TransferFactor.Toral` to the root subtype. It identifies symmetry, the two groups of units and the norm predicate, and gives equivalences for the χ-data and their continuity. This is a comparison of two presentations of the field-valued data. It makes no assertion about reciprocity or about the cochain on the Weil group.
