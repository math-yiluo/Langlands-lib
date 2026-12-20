# The real norm-one pairing at the fixed point −1

`Langlands.Endoscopy.LocalDuality.RealQuadraticPairingStatement` gives two
concrete formulas to compare with the [norm character](QuadraticPairing.md).
The source for the pairing and its use here is T. Kaletha, *Lectures on
the Stable Trace Formula with Emphasis on SL₂*, Examples 3.4 and 3.14,
Remark 3.27, (3.5.1) and Example 3.37, pp. 61, 65, 69–70 and 74
(`singapore-endoscopy-beyond-2024`, PDF pp. 74, 78, 82–83 and 87,
SHA-256 `4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).
The formulas below specialize this pairing to a group of order two.

Let $E/\mathbf R$ be quadratic, $T$ its norm-one torus, and $s$ the
[nontrivial fixed point](QuadraticKappa.md) in the dual torus. We use
$\mathbf C$ as separable closure and write $\sigma$ for conjugation.
The proposition asks for a unique character $\chi$ on $H^1(\mathbf R,T)$
with $\chi(\partial t)$ equal to the sign of membership in the norm group
($+1$ for a norm, $-1$ otherwise). For either embedding $E\hookrightarrow
\mathbf C$ it requires each of the following conditions on a character
to be equivalent to this normalization.

* Its graph is `HasRealNormValue` at $s$. For a class $c$ and a value
  $v$ this predicate requires an anti-invariant cocharacter $x$ with
  $s(x)=v$ and a locally constant cocycle representing $c$ taking
  $\sigma$ to $x(-1)$. Evaluation uses the geometric points of $T$.
* For every locally constant cocycle $z$ representing $c$, the coordinate
  of $z(\sigma)$ at the chosen embedding is a real unit $r$, and
  $\chi(c)$ is its sign. The coordinate uses the kernel inclusion into
  $(E\otimes_{\mathbf R}\mathbf C)^\times$ and sends $a\otimes b$ to
  $\tau(a)b$ for the chosen embedding $\tau$.

To see the origin of the formulas, the Galois action in that coordinate
is $u\mapsto\bar u^{-1}$. The cocycle condition forces $r$ to be real,
and a coboundary changes it by a positive factor. A cocharacter of
coordinate $n$ is anti-invariant and gives $r=(-1)^n$ on evaluating at
$-1$. For the exponential boundary in the evaluation cup of (3.5.1),
use the logarithm $n\mapsto n/2$ of $s$ with exponential $e^{2\pi i x}$.
Its difference at $\sigma$ is $n\mapsto -n$. Evaluating this on
$\sigma z(\sigma)=z(\sigma)^{-1}$ gives $r$. The real invariant of the
cyclic class is $0$ or $1/2$ according as $r$ is positive or negative.
This explains the sign convention. The Lean statement compares the two
explicit formulas with the norm boundary.
