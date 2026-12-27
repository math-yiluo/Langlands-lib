# The full Aubert comparison at even orthogonal flags

For the $p$-adic matrix group $G=\mathrm O^d_{2m+2}(F)$ of `EvenComparison`,
let $K=\mathrm{SO}^d_{2m+2}(F)$ and let $s$ be any `StandardFlag`.
`specialComponent` packages the openness of $K$. `flagParabolic` gives
$P=MU$ with groups `fullP s`, `fullM s`, `fullN s` and the semidirect
decompositions of `outer s` and `inner s`. The induction on the source
side of every comparison below is the normalized induction of `outer s`.

Fix a rational realization of $K$ matching the signed terminal family for
`index m d`. Write $D_G$ for the resulting assembled functor. Supply a
parabolic $Q$ with the same Levi and an `OppositeChart` as specified below.
The chart identifies both connected parabolics, the common connected Levi
and both radicals in rational coordinates.

* If there is no wing or the common cuts reach $m$, `stableReflection`
  puts the chosen outside involution in $M$. Use the chart in which $Q$
  is standard and $P$ is opposite. Given a matching Levi family,
  `stableAubert` applies `matchedMate` to give
  $$D_G i_P \simeq \chi_z \otimes i_Q D_M,$$
  with $z$ the orientation sign on the exterior roots and $\chi_z$ trivial
  on $K$ with outside value $z$. The isomorphism is natural on finite-length
  smooth $M$-modules, including those with reducible restriction to $M\cap K$.
* If a wing is present and the common cuts do not reach $m$, the whole
  parabolic is contained in $K$. `wingLevi` deduces $M\le K$. Use the chart
  in which $P$ is standard and $Q$ is opposite. `wingAubert` applies
  `assembledInside` to obtain $D_G i_P\simeq i_Q D_M$ on finite-length
  modules. Here $D_M$ is the connected functor. The two supports are
  exchanged by the reflection, as in `wingInd`.

For ambient center ranks $Z$, `stableAubertLabel` uses a Levi extension
system on the reindexed matched family with ranks `Z.levi` computed from
the exterior roots. `wingAubertLabel` uses the connected Levi packet models.
In both cases the result on an irreducible model is an `AssembledComparison`
with target the induction of the assigned dual representative and character
`Z.correction`. Thus the same component correction is available for maps
and summands. These label comparisons use `matchedLabel` and `insideLabel`.

This specializes the derived comparison for AGIKMS, §§6.1 and 6.3 and
Appendix B.3–B.5. The hypotheses retain the rational charts and terminal
families. The matrix description supplies the component tests for all flags.
