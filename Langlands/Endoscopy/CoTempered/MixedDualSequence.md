# A signed extension in prescribed ordinary models

Consider a short exact sequence $X\to Y\to Z$ of the twisted GL inputs, in
positive rank. Suppose $Y$ is a standard quotient for the multisegment $M$,
and suppose its ordinary cut quotient in degree
$k=|\operatorname{cusp}(M)|-1$ is isomorphic to $V$. Require also a support
and a reverse cut comparison for $V$, recorded together with the forward
comparison and support in `DualPair`. Let $X,Z,U,W$ be irreducible, and give
the two terminal comparisons from $X$ to $U$ and $Z$ to $W$, with the chosen
actions $S,A$ on $U,W$ and scalars $r,\beta$.

`Sequence.signedDual` then gives a nonsplit extension $U\to V\to W$ with
an actual signed middle action inducing $rS$ and $\beta A$. This is the
conditional operator construction for the comparison of AGIKMS, Proposition
4.5.2 (printed pp. 94–95). The ordinary middle comparisons and the two
terminal scalar comparisons are hypotheses of the construction.

* `Sequence.inputs` retains the underlying maps. `supportLeft` and
  `supportRight` pass the middle support to the ends.
  `TerminalComparison.dualAt` recovers each ordinary comparison at that
  degree using the signed class criterion.
* `DualAt.model` chooses the ordinary isomorphism. Composing with the
  projection gives a resolution since the isomorphism preserves its kernel
  and surjectivity. `Sequence.outputs` applies `ChainMap.Exact.induced`
  to the three resolutions. It retains both induced maps.
* `Sequence.dualExtension` passes the support of $V$ to $U$ through this
  new inclusion. Reversing the irreducible comparison gives the required
  return to $X$. Together with the return to $Y$, this rules out a
  retraction by `Original.extensionOfReturn`.
* `Sequence.signedDual` obtains scalar endomorphisms of $Y$ from its standard
  quotient presentation and uses `Sequence.signedOn` on the resulting
  nonsplit extension. No irreducibility or semisimplicity of $V$ is used.
