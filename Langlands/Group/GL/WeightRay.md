# Central translation into weight chambers

`Langlands.GeneralLinear.BlockShape.WeightRayStatement` concerns a block shape
$B$ of size $n$, integral block weights $w$, and a unit $\pi$ of a normed
field $K$. It has two conclusions.

* For a field homomorphism $f:K\to L$ which is a topological embedding,
  membership in `B.WeightChamber π w` is equivalent to membership after
  applying $f$ to the matrix and to $\pi$.
* Suppose $\|\pi\|<1$ and $w$ is strictly decreasing. Put
  $z=\operatorname{diag}(\pi^{2w_i}I_i)_i$ in the block Levi.
  For every compact subset $S$ of the Levi, all sufficiently large natural
  numbers $k$ satisfy
  \[
    z^k x \in B.\mathrm{WeightChamber}(\pi^k,w)
    \qquad (x\in S).
  \]
  The same $k$ works throughout $S$.

This is an internal matrix estimate for the corresponding central
translations in Xu, *On the cuspidal support of discrete series for
p-adic quasisplit Sp(N) and SO(N)*, Appendix C, lines 2702–2738 of
`1504.08364.tex`. The two scales in `WeightChamber` put a gap of at least
one power of $\pi^k$ on each side of the separating test. The embedding
assertion lets the tests pass between rational and geometric coordinates.
