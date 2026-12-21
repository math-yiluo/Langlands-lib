# The pair of cocycle and adjoint cochain

`EndoscopicPairStatement` translates the coordinates in Lemma 3.1.2
of Kaletha, *Covers of reductive groups and functoriality*, into the
pair of (3.1.3) and describes the lifts used in (2.6.2) and (3.1.4).
See pp. 33 and 45–47 of `kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.

Use the cocharacter lattice $Y$ of the torus of $H$ and an integral
module $N$ with basis $(e_i)$ indexed by the simple coroots. The
equivariant map $f:N\to Y$ sends $e_i$ to $\alpha_i^\vee$ and $W$
acts on this basis by $\pi$. Thus $N$ models the coroot lattice and
`adjointMap f` restricts characters from $Y$ to $N$. A list of values
$d_i$ determines a character `adjointPoint e d` on $N$ by linear
extension in the additive model of $\mathbf C^\times$.

Take a normalized locally constant section with matrix part $m$ and
a locally constant permutation action $\pi$. Assume the simple root
homomorphisms are injective and that `RootMultiplier` holds with signs
$\epsilon_{\sigma,i}$. Let $z$ be a `TwoCocycle` on $W$ with values in
the dual of $Y$. The relation from `PinningCorrectionStatement` is
the compatibility hypothesis,
$$
 z(\sigma,\delta)(\alpha_i^\vee)
   =\epsilon_{\sigma,i}\epsilon_{\delta,\pi(\sigma)^{-1}i}
     \epsilon_{\sigma\delta,i}^{-1}.
$$

Set $c(\sigma)(e_i)=\epsilon_{\sigma,i}$. The assertion is that $c$ is
locally constant, normalized, and killed by two, with
$c(\sigma)\,{}^\sigma c(\delta)=c(\sigma\delta)f^*z(\sigma,\delta)$.
The pullback here is `cocyclePull`. Hence if $z$ is also killed by two,
the pair has the compatibility and order required in (3.1.3).

There exists a normalized locally constant lift $x$ of $c$ to the dual
of $Y$. For every lift the `correctedFactor`
$$
 z(\sigma,\delta)x(\sigma\delta)
 \bigl(x(\sigma)\,{}^\sigma x(\delta)\bigr)^{-1}
$$
is trivial on the coroot lattice. Changing the simple root signs by
$d_i$ changes $c$ by the coboundary $d\,{}^\sigma d^{-1}$ of the
corresponding point of order dividing two. This gives the independence
of the second coordinate modulo adjoint coboundaries.
