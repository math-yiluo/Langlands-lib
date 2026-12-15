# Equivalences and transport of parity

These five propositions are stated here without proofs. Each quantifies over an arbitrary group $\Gamma$, `ConjugationData` $(c,d)$ on it, a natural number $N$ and a homomorphism $\rho:\Gamma\to\mathrm{GL}_N(\mathbb C)$. They use the [pairing and sign conventions](ConjugateDuality.md) of Mok §2.2. Irreducibility and admissibility play no role. The statements with a parity variable quantify over all complex scalars, with membership in $\{1,-1\}$ built into both parity predicates.

## Coordinate comparisons

* `ConjugateDualityPairingStatement` equates conjugate self-duality with the existence of a nondegenerate invariant pairing. In coordinates, multiplying the intertwiner equation on the left by $\rho(c(g))^t$ gives the invariance equation for its Gram matrix.
* `ParityMatrixStatement` says that `HasParity` and `HasMatrixParity` agree at every sign. For $B(x,y)=x^tAy$, nondegeneracy amounts to invertibility and the symmetry identity with $x,y$ exchanged reads $A^t=\varepsilon A\rho(d)$. This is the passage from (2.2.4)–(2.2.5) to (2.2.6).

## Transport

* `ParityChangeLiftStatement` preserves both unsigned duality and each parity in both directions under `changeLift a` for every $a\in\Gamma$. This is the independence asserted after (2.2.5). For $w'=wa$, transport the form to $B'(x,y)=B(\rho(a)x,y)$. The symmetry calculation uses $c^{-1}(a)=d\,c(a)d^{-1}$, so $d'=c^{-1}(a)da$. Changing back by $a^{-1}$ reverses the operation.
* `ParityChangeBasisStatement` gives the same equivalences under `changeBasis` by every $P\in\mathrm{GL}_N(\mathbb C)$ and equality of determinant characters. For the convention $P\rho(g)P^{-1}$ the transported pairing takes $P^{-1}x,P^{-1}y$ as arguments. This accounts for passage to equivalence classes in AGIKMS.
* `ParityCharacterTwistStatement` takes a character $\chi:\Gamma\to\mathbb C^\times$ satisfying $\chi(c(g))=\chi(g)^{-1}$. It asserts that $\kappa=\chi(d)$ is a sign, unsigned duality is equivalent before and after twisting, and
  $$\operatorname{HasParity}(\chi\otimes\rho,\varepsilon\kappa)\iff
    \operatorname{HasParity}(\rho,\varepsilon),\qquad
    \det(\chi\otimes\rho)=\chi^N\det\rho.$$
  `characterTwist` multiplies each matrix by the scalar matrix of $\chi(g)$. The two scalars in the invariance equation cancel. Since $c(d)=d$, one has $\kappa^2=1$, so the same form works in both directions with the indicated sign. The determinant formula comes from the determinant of the scalar matrix. Mok (2.1.7) uses conjugation by $w$ in the opposite direction, equivalently obtained by substituting $c(g)$ into that equation. In (2.1.8) the value on $w^2$ is specified. Starting with $\varepsilon=(-1)^{N-1}$ recovers the twist calculation following (2.2.7)–(2.2.8). This concerns only the underlying representation. It gives no construction or image characterization of an L-embedding. The twist sign $\kappa$ is independent of the notation for a discriminant character in the even orthogonal case.

## Sources

* Mok, `mok-1206-0882-v5`, §2.1 p. 9 (2.1.7)–(2.1.8), §2.2 pp. 11–12 (2.2.3)–(2.2.8), including the first direction of Lemma 2.2.1. PDF SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, `agikms-2410-13504-v3-pdf`, §1.5 pp. 19–20, equivalence classes and the sign and determinant conditions. PDF SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
