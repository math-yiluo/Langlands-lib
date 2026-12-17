# Fourier and regular nilpotent transfer constants

`Langlands.Endoscopy.Tempered.WeilTransferStatement` isolates the Weil-index
calculation in AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Lemmas D.3.1–2 (pp. 185–188), applied
on p. 189. See also p. 190 for the integral convention.
The PDF is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

For a nontrivial continuous unitary additive character $\psi$ and a bilinear
form $\beta$, `halfDiagonal` is $x\mapsto\psi(\beta(x,x)/2)$.
`fourierTransferFactor` is the quotient of its `Theta.weilIndex` by the
corresponding primed index with the same $\psi$. For nondegenerate symmetric
forms over the nonarchimedean field this is the quotient of phases of the
stabilized Gauss integrals. `normalizedNilpotentFactor` implements the
formula on p. 186, the quotient of the Whittaker and opposite-splitting
transfer factors at related strongly regular elements multiplied by the
pairing of the orbit invariant with $s$. These are scalar operations.
They do not choose the related elements or the orbit.

## Root spaces

On a symmetric root pair over $K=F_{\pm\alpha}$ the quadratic extension is
$K(\sqrt d)$. In norm coordinates its form, up to a nonzero factor, is
$x^2-dy^2$. The additive character $\chi$ on $K$ can incorporate both the
trace and that factor. `RootRescaling` describes the two characters before
and after rescaling by $b$. Its index is the Hilbert symbol $(d,b)_K$ for
this plane, one for an unchanged character, and the product for orthogonal
sums. The two coordinate maps may differ, covering in particular isometric
hyperbolic summands. `RootRescalingLaw` asserts that both characters are
of second degree and the index multiplies the original Weil index to give
the new one. The presentation contains no equality of Weil indices.

## Synchronized forms

Over a characteristic-zero nonarchimedean local field, take two finite
vector spaces with bilinear forms. Use additive homeomorphisms to express
their half diagonals as $q_S+q$ and $q_S+q'$, with the same nondegenerate
toral form $q_S$. The canonical root forms $Q,Q'$ and the restricted forms
$q,q'$ have rescaling presentations of signs $ab,a$, respectively. Thus
$b$ is the product on the excess symmetric roots. With the splitting
adapted to the regular nilpotent element the orbit pairing is one. Assume
$\Delta_{\rm opp}\ne0$, $\Delta_w=(\epsilon_T/\epsilon_{T'})\Delta_s$
and $\Delta_s=b\Delta_{\rm opp}$. Here $s$ in $\Delta_s$ denotes the
original splitting. The three nonzero epsilon values, indexed by the same
$\psi$, stand for the central factors of the common transferred torus and
the two minimal Levi tori.

The assertion for the product $c$ of the Fourier and nilpotent factors is
\[
 c=\frac{\gamma(Q,\psi)}{\gamma(Q',\psi)}
   \frac{\epsilon_T(\psi)}{\epsilon_{T'}(\psi)}.
\]
It then asserts $c=1$ given the two Kottwitz identities
$\gamma(Q,\psi)=\epsilon_S(\psi)/\epsilon_T(\psi)$ and
$\gamma(Q',\psi)=\epsilon_S(\psi)/\epsilon_{T'}(\psi)$.

This is a conditional reduction. Constructing the root presentations and
synchronized forms from groups, identifying the adapted splitting, proving
the transfer-factor change laws and evaluating the epsilon functions by
Kottwitz's theorem are separate mathematical inputs. The assertion does
not require a packet identity or a proportionality of distributions.
