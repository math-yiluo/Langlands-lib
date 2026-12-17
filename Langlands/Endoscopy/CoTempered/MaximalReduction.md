# Reducing the scalar local intertwining relation to one block

`Langlands.Endoscopy.CoTempered.MaximalReductionStatement` isolates the
inductive argument of AGIKMS Lemma 6.2.1. For any presentation `D` with
`t` GL blocks and a `Tower D`, assume `Tower.GLNormalization` and
`Tower.MaximalLIR`. The conclusion `D.ScalarLIR` says that for **each**
inducing occurrence and summand, with inclusion $e_j$, and each $u\in N_\psi$,
\[
  R^{\rm self}_D(u)e_j v = \langle s_u,\pi_j\rangle_\psi\,e_j v
  \quad\text{for every }v.
\]
This is (LIR) on p. 31. The paired element is $s_u$ and there is no trace,
Arthur-element shift or component-index factor in the conclusion.

## Data for a presentation

* `Blocks` equips an `ECR.Catalog` with a coefficient field $E$, a Weil
  group variable $W$ with conjugation data, and actual irreducible GL
  Arthur representatives. Equality of the catalog blocks detects their
  GL classes including dimension. `Level` records an `ECR.Parameter`,
  a `PairedPacket` on its full component quotient, and irreducible smooth
  models of the labels. The co-tempered test is triviality on the Arthur
  factor **after** interchange, hence triviality on the original Deligne
  factor. The two factors are ordered Deligne then Arthur before interchange.
* `Presentation S T t` takes the residual level `S` to `T`. Number the GL
  blocks from zero at the inside. Each has the co-tempered test and both
  the catalog and matrix versions of conjugate self-duality. The ambient
  block multiset adds these blocks and their conjugate duals. The type
  test is unchanged on passing between the two classical groups. A
  `Packet.BlockInclusion` retaining residual good occurrences supplies the
  component map (injective by `Packet.BlockInclusion.injective`).
* The fixed GL representations are included in the inducing model `ind x`
  for a residual class $x$. Its group is a subgroup of the ambient group,
  with the Levi action understood to be inflated. `Inducing.Sec` and `act`
  are smooth induction with right translation and a supplied normalizing
  character (the positive half modulus in the application). `Packet.InductionData`
  matches the family of all summands over all inducing occurrences with the
  ambient occurrences, preserving labels. For each inducing occurrence, the
  injective equivariant maps `emb` give unique finite sum decompositions of
  the entire induction. Repeated packet labels keep their separate indices.
* The group `N` acts by a monoid homomorphism `op` into complex linear
  endomorphisms commuting with the ambient action. This encodes the
  multiplicativity used on p. 104, attributed there to Proposition 1.7.2
  and KMSW Lemma 2.5.3. `apply_op` gives the value of this operator at
  $g$ as the linear Levi isomorphism `extension` applied to the value
  `raw` of the normalized intertwiner at $g$. This includes the extension
  in the action throughout. `raw` only needs its function values.
* `Generated` uses **subgroup** closure of the residual generators, the
  permutations preserving the GL block classes, and the reflections at
  individual indices. `s` takes products to sums. Its values on these
  generators are respectively the component inclusion, zero, and the
  occurrence generator of the corresponding good block (zero for other
  types). Thus the generator data implement the formula on p. 30 without
  choosing a word for every group element. Repeated good blocks give
  equal generators by `Packet.GoodFamily.gen_eq`.

## Inputs at a cut

`Tower.more` removes the outermost GL block of `D` with $t\ge 2$. The
inner presentation `I` goes from `S` to an intermediate level `M` with
$t-1$ blocks. `O` is the one-block presentation from `M` to `T`. The
following hypotheses separate the calculations on pp. 104–105.

1. `Restriction` identifies the pairing of each ambient occurrence on
   residual components with the inducing character. It is used for `D`
   and again for `O` (`Stages.restrict`). The full orthogonal group uses
   `GoodFamily.Full`, retaining determinant-one and determinant-minus-one
   representatives. `Outer` detects the latter by `evenDet`. `Residual`
   supplies an involution $\epsilon$ in the inducing subgroup, required
   to have nontrivial ambient component when the outer case occurs. With
   $w=\epsilon$ there and $w=1$ otherwise, the raw operator acts on values
   by $\pi_M(w^{-1})$, and the extension on the value space is
   $\langle b,\pi_0\rangle_{\psi_0}\pi_M(w)$. The latter input is the
   consequence of the twisted endoscopic normalization and (ECR2) used
   on p. 105. The two operators still have to be composed.
2. `Merged` gives a block parabolic of $\mathrm{GL}_{\sum k_i}(E)$ with
   block sizes in the reverse of index order and its smooth induction.
   `Permutations.descend` gives faithful linear coordinates on the large
   induction in which a permutation acts pointwise by $R_\sigma\otimes 1$.
   Here $R_\sigma$ acts on the merged GL induction. `GLNormalization` asks
   only for $R_\sigma=1$ there, the input from Theorem 3.5.1 with the
   Whittaker normalization on the standard module.
3. `Stages.view` embeds the induction into functions on the ambient group
   with values in $U\otimes I_P^{\rm inner}$, where $U$ is the outer GL
   model. `Stages.descend` identifies each inner reflection pointwise
   with $1_U\otimes R_I(u_i)$. `Path` selects the inner and outer summands
   over the given inducing occurrence with the same final occurrence.
   The equivalences `matchOcc` fix the outer pair by its endpoint and then
   fix the inner pair by the intermediate occurrence. No choice of one
   representative for several copies of a class enters the comparison.
4. `Through.incl` embeds the selected outer induction into the original
   one. In staged coordinates `values` identifies it with $1_U\otimes e$
   on values, where $e$ is the inner summand inclusion. `factors` places
   every vector of the given final summand in the image of the corresponding
   outer summand. `Through.last` intertwines the last reflection on this
   whole intermediate induction with the reflection for `O`. These
   descent identities and the GL descent are the specific inputs attributed
   to KMSW Lemma 2.7.2 on p. 105. They contain no evaluations by a packet
   scalar on the multiblock induction.

`Tower.MaximalLIR` asks for `O.ScalarLIR` at each cut and for the single
remaining block at `Tower.single`. This makes explicit the uses of the
maximal theorem down the chain of smaller groups, where the source invokes
induction. `Tower.empty` also allows zero blocks, requiring generation,
residual data and restriction with the empty permutation acting trivially.
It uses no maximal or GL normalization hypothesis.

## Scope and source

This is a derived conditional statement. In the intended specialization
$F$ is nonarchimedean of characteristic zero, $E=F$ or a quadratic field,
and $W=W_E$. The catalog, classical point groups, component characters,
parabolics, half moduli, representations, normalization and transitivity
maps must be supplied with their intended meanings. The statement works
for general models satisfying the listed equations. It does not construct
those data from local fields, identify the abstract normalizer with the
dual centralizer calculation, derive the extension identity from (ECR2),
or derive the packet decomposition, selection and restriction from
tempered packets by Aubert duality. These and the stated operator inputs
isolate the parts of the application left to Hypothesis 6.1.1 and the
other results invoked in the source. No assertion of unitarity, general
packet classification or distributional (A-LIR) enters the reduction.

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
See §§1.5–1.6 pp. 20–21, §1.10 pp. 29–31, Theorem 3.5.1 p. 78,
§6.2 Lemma 6.2.1 and its proof pp. 104–105 and the operator formulas
in §6.3 p. 106.
