# Proper Levi presentations for real tempered transfer

`Langlands.Endoscopy.Real.Tempered.TemperedLeviStatement` states the parameter step of the reduction in [A, E.3, pp. 197, 199]. It asks for a presentation of **every** bounded nondiscrete parameter, the degree inequalities for **each** such presentation and its compatibility with **each** supplied embedding. This file states the result without proving it. It concerns standard representations of parameters up to equivalence. Identification with rational Levi embeddings and their maps of L-groups is a further input to a group-theoretic application.

## Standard representatives

`Side.real` uses $E=\mathbb R$, $W=W_{\mathbb R}$ and trivial conjugation. `Side.complex` uses $E=\mathbb C$, $W=\mathbb C^\times$, $c(z)=\bar z$ and $j^2=-1$. `Block` is a finite-dimensional complex matrix representation of $W$ satisfying `Parameter.IsL` at the archimedean place and `BoundedOnWeil` (compact closure of the image). It has no Deligne or Arthur factor. `GLDiscrete` means positive dimension and irreducibility, without a parity test. `Discrete` asks for a multiplicity-free sum of irreducible conjugate self-dual blocks, using equivariant coordinates and pairwise absence of representation equivalences. The ordinary self-dual case is included by $c=1$. This is the constituent condition of [Ar, pp. 7–8, 33] and its unitary version [M, pp. 11–13, 25], applied separately to the classical factors. The empty sum is allowed.

`Datum` records two slots indexed by `false,true`. `Fits` reuses `Classification.Index.degree` and the parity tests of `Parameter.ConjugateDuality`. The index gives the following connected families in this application.

| Slot | Group | Standard degree and requirements before character twist |
|---|---|---|
| Real, first | $\mathrm{SO}_{2m+1}$ | $2m$, alternating, determinant one |
| Real, second | $\mathrm{Sp}_{2m}$ | $2m+1$, symmetric, determinant one |
| Real, second | $\mathrm{SO}_{2m}^{\eta}$ | $2m$, symmetric, determinant $\eta$ |
| Complex, either | $\mathrm U_n$ | $n$, conjugate parity $(-1)^{n-1}$ for $n>0$ |

The `evenO` index retains only the standard representation, as appropriate up to the even outer symmetry. It does not classify representations of the disconnected group. `none` means split and `some ()` means the sign of $W_{\mathbb R}/\mathbb C^\times$. As in [Ar, p. 12], the discriminant is trivial at degree zero and nontrivial for an elliptic even orthogonal slot of degree two. A remaining split $\mathrm{SO}_2$ in a proper Levi is read as a $\mathrm{GL}_1$, hence contributes a pair of characters to the standard representation. There is no extra parabolic in that torus. This convention explains the difference from the terminal full orthogonal group in `Classification.Index.ProperLevi`.

A simple datum has exactly one positive degree. Its parameter can have **many** constituents. A composite has two positive degrees. Zero slots pad a simple datum or a residual group, including the entirely empty middle of a symmetric Levi. The latter has total degree zero and is treated separately from simple and composite data. In particular $\mathrm{Sp}_0$ has degree one even though the group is trivial.

## Embeddings and descent

`Datum.Embedding` records the effect on the Weil representation. It gives continuous unitary characters $\chi_i$ with $\chi_i^c=\chi_i^{-1}$ and coordinates for the direct sum of $\chi_i\phi_i$. For [Ar, pp. 10–12] use trivial characters except for the possible quadratic multiplier on the odd-dimensional orthogonal representation. The linear formulation also allows central character changes preserving self-duality. For [M, (2.1.7)–(2.1.11), Lemma 2.2.1, p. 21] the signature is $\kappa_i=\chi_i(-1)$. On two positive slots the parities $(-1)^{n_i-1}\kappa_i$ must be opposite. These coordinates capture the standard images. An application must supply the corresponding admissible embeddings and identify representatives under conjugacy.

For `l : Levi d`, the fields `part i` give equivariant decompositions

$$
 \phi_i\simeq\bigoplus_j a_{ij}\ \oplus\ \phi_i^0\ \oplus\ \bigoplus_j(a_{ij}^c)^\vee.
$$

`PairedSum` uses the inverse transpose at $c(w)$ in the right wing. Read the right blocks in reverse order when putting the Levi on the diagonal. `l.Occ` keeps distinct occurrences even of isomorphic blocks. The $a_{ij}$ are ordinary discrete GL parameters. Each residual slot is discrete and in the same family with the same extension or discriminant. At least one slot loses a pair. The other may be unchanged. `Levi.Lift` retains the embedding characters on nonempty residual slots and requires the same decomposition of the full image with left blocks equivalent to $\chi_i a_{ij}$. The right blocks then use the dual of the conjugate of this **twisted** block. No injectivity of the map forgetting the two slots is assumed.

The origin of the statement is descent to a square-integrable Levi parameter in [Ar, §6.6, p. 354] and [M, §7.6, p. 212]. The linear algebra needed for existence separates non-self-dual pairs and pairs of equal constituents in the multiplicity spaces, leaving distinct self-dual constituents of the required parity. The lift requires distributing each character through that decomposition. `Levi.Decreases` asks for

$$
 N=N_0+2\sum_{k\in\mathrm{Occ}}n_k,\qquad N_0<N,\quad n_i^0<N,\quad n_k<N.
$$

Here $N_0$ is the **sum** of residual degrees. The factor balances and positivity of at least one block give the numerical argument, compare [M, (3.3.1)–(3.3.2)]. The analytic induction and transfer laws in the real case are separate from these decompositions.

## Sources

* **Ar** — Arthur, *The Endoscopic Classification of Representations*, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`, §§1.2, 1.4, 2.1, 6.6, printed pp. 7–12, 33, 56–57, 61, 353–355.
* **M** — Mok, arXiv:1206.0882v5, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`, §§2.1–2.2, 2.4, 3.3, 7.6, pp. 9–13, 21, 25, 50, 212.
* **A** — Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, Appendix E.2–E.3, pp. 197, 199.
