# Restriction from the unitary L-group

`Langlands.Endoscopy.Parameter.UnitaryExtension` gives four proposition statements for the group-theoretic part of Mok's Lemma 2.2.1. They quantify over a group $W$ in any universe, a subgroup $H$, a `Lift H` (index two and $c\in W\setminus H$), and a positive integer $N$. In the local application $W=L_F$ and $H=L_E$ for a quadratic field extension. The action is inflated from the two-element quotient, so extra parameter factors contained in $H$ act trivially on the dual group. A section over $L_F$ uses the pullback of the Weil form of the L-group along the projection to $W_F$.

The statements concern actual homomorphisms. They impose no continuity, admissibility, irreducibility or boundedness, and assert no injectivity on conjugacy classes. They do not cover the split étale case.

## Sections and the two cosets

Write $G=\mathrm{GL}_N(\mathbb C)$ and $\varepsilon=(-1)^{N-1}$. Mok's $\Phi=\Phi_N$ is `Shimura.KottwitzDual.signedAntidiagonalUnit N ℂ`. Its entry in row $i$, column $N-1-i$ is $(-1)^i$ in zero-based indices. Thus $\Phi^t=\Phi^{-1}=\varepsilon\Phi$. By `glTwist_one`, `theta` is the pinned automorphism
$$\theta(g)=\Phi(g^{-1})^t\Phi^{-1}.$$
There is no complex conjugation on matrix entries. `action` sends $H$ to the identity and its complement to $\theta$. The homomorphism law uses the index-two multiplication rule and `glTwist_glTwist`.

`LGroup` is the semidirect product with multiplication
$$(g,w)(g',w')=(g\,\mathrm{action}(w)(g'),ww').$$
A `Section` is a homomorphism $s$ with $s(w)=(f(w),w)$. Its `restrict` is the homomorphism $\rho=f|_H$, since the action on $H$ is trivial. Neither the L-group nor its sections depend on the choice of $c$.

Put $C=f(c)$, $\gamma(h)=c^{-1}hc$ and $d=c^2$. The latter two are `l.data.c` and `l.data.d` from [ConjugationData.ofLift](ConjugateDuality.md), using normality and square membership at index two. The equations `Relations` read
$$\rho(h)C=C\theta(\rho(\gamma(h))),\qquad C\theta(C)=\rho(d).$$
They come from $hc=c\gamma(h)$ and $cc=d$. In particular the conjugation points in the direction of (2.2.3) and (2.2.8). `ReconstructionStatement` says these equations are necessary and sufficient for a section with the specified $\rho,C$, and every section satisfies `reconstruct`,
$$ f(w)=\begin{cases}\rho(w)&w\in H,\\ \rho(wc^{-1})C&w\notin H.\end{cases} $$
This explicit converse uses the two normal forms $h$ and $hc$. To multiply them, move $c$ past an element $h$ by $ch=\gamma^{-1}(h)c$, then replace $cc$ by $d$. The two equations give the same operations on the proposed images. This explains the reconstruction target independently of the auxiliary two-factor group in Mok's argument.

## Matrix coordinates

`GramStatement` compares the relations for each fixed $C$ with the two equations
$$\rho(\gamma(h))^t A\rho(h)=A,\qquad A^t=\varepsilon A\rho(d),\qquad A=\Phi C^{-1}.$$
Indeed $C=A^{-1}\Phi$, so the first relation reads $A\rho(h)A^{-1}=\rho(\gamma(h))^{-t}$, and the left side of the second relation is $C\theta(C)=\varepsilon A^{-1}A^t$. These reversible calculations give (2.2.8) and (2.2.7) respectively, including the order of $A$ and $\rho(d)$.

`Extendible` asks for equality with the restriction of some section. `ExtensionStatement` equates it both with `HasMatrixParity` at $\varepsilon$ and with `ForUnitary`, the [bilinear convention](ConjugateDuality.md) at that sign. The first comparison eliminates $C$ using the bijective substitution above. The second uses the coordinate comparison of [ParityMatrixStatement](ParityComparisonStatement.md).

## Twisted image

Take a character $\chi:H\to\mathbb C^\times$ and a complex sign $\kappa=\pm1$. Require $\chi(\gamma(h))=\chi(h)^{-1}$ and $\chi(d)=\kappa$. In (2.1.7) Mok uses $chc^{-1}$. Substituting $\gamma(h)$ there and inverting gives the stated condition, and the substitution is bijective. These are the algebraic inputs of (2.1.7)–(2.1.8). No class field theory or construction of $\chi$ is asserted.

Under the first-coordinate identification in §2.2, (2.1.9) gives $\tau=\chi\otimes\rho$ on $H$. `TwistedImageStatement` equates existence of such a section with each of

* `HasMatrixParity` of $\tau$ at $\varepsilon\kappa$,
* `ForUnitary` of `characterTwist τ χ⁻¹`.

The two scalar factors in the invariance identity cancel. In the transpose identity $\tau(d)=\kappa\rho(d)$ and $\kappa^2=1$, so the same $A$ works in both directions. Untwisting recovers the standard sign even when the initial character was nontrivial. This describes the image of twisted restriction without constructing the full L-embedding. The four propositions are stated here without proofs.

## Source

C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, `mok-1206-0882-v5`, PDF SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`. See p. 6 (1.0.2), §2.1 pp. 6–7 (2.1.1) and the Weil action, p. 9 (2.1.7)–(2.1.9), §2.2 pp. 11–13 (2.2.2)–(2.2.8) and Lemma 2.2.1.
