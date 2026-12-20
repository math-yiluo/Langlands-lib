# The selected standard module in AGIKMS Lemma 6.4.3

This module states Lemma 6.4.3 of H. Atobe, W. T. Gan, A. Ichino, T. Kaletha,
A. Mínguez and S. W. Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3 (statement and proof,
pp. 112–114), `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, for the
selected highly non-tempered summand $\pi\subset I_P(\pi_M)$. Its conclusion is
`StarMaps.Specialization` from `Langlands.Endoscopy.CoTempered.StarEquation`.
The file states the theorem as the proposition `SelectedStandardStatement` and
does not prove it.

## The lemma in the source

Write $\mathcal I(\mathfrak m)\rtimes\tau$ for the standard module of $\pi$
selected inside the sorted induction $I_{P_2}(\pi_{M_2})$, $R(w_2)\colon
I_{P_2}(\pi_{M_2})\to I_{P_1}(\pi_{M_1})$ and $R(w_1)\colon I_{P_1}(\pi_{M_1})\to
I_P(\pi_M)$ for the normalized intertwining operators of the main diagram, and
$R(w_u')=R_{P_2}(w_u',\tilde\pi_{M_2},\phi_{M_2})$ for the normalized reflection
on the top induction. The lemma says:

1. the image of $R(w_1)\circ R(w_2)$ on $\mathcal I(\mathfrak m)\rtimes\tau$ is
   exactly $\pi$;
2. if $2\beta+1$ is even, $R(w_u')$ is the identity;
3. if $2\beta+1$ is odd, $R(w_u')$ acts on $\mathcal I(\mathfrak m)\rtimes\tau$ by
   the scalar $\langle e(\rho_{\mathrm{GL}},2\alpha+1,1),\tau\rangle_{\phi_\tau}$.

## The Lean objects

The data are those of `StarEquation`: `D : StarData` carries the
representation `D.π` of the ambient group, its distinguished inclusion
`D.incl : π → D.I` into the maximal induction (with a retraction), the selected
standard module `D.std`, and the Arthur length `D.b`, which plays the part of
$2\beta+1$. `M : StarMaps D` carries the top induction `M.P₂`, the injective
inclusion `M.into : D.std → M.P₂` of the selected standard module, the top
operator `M.top`, and the vertical map `M.vertical : M.P₂ → D.I`. The column
`C : MainDiagram.Column M.P₂ D.I` from `Langlands.Endoscopy.CoTempered.MainDiagram`
supplies the intermediate induction `C.P₁`, the map `C.reorder : M.P₂ → C.P₁`
(the role of $R(w_2)$) and the surjection `C.quotient : C.P₁ → D.I` (the role of
$R(w_1)$, whose image is $I_P(\pi_M)$); `C.vertical` is their composite.

The conclusion `M.Specialization` says that the range of
`M.vertical ∘ M.into` is the range of `D.incl` (part 1) and that
`M.top (M.into v) = c • M.into v` for every `v`, where `c = 1` when `D.b` is
even and `c = D.residualValue` when `D.b` is odd (parts 2 and 3).
`D.residualValue` is the pairing of the packet label of $\tau$ with the
generator of its marked block, that is
$\langle e(\rho_{\mathrm{GL}},2\alpha+1,1),\tau\rangle_{\phi_\tau}$.

### `StarData.LargestProper`

`D.LargestProper` asks for a surjective intertwining map `q` from the selected
standard module onto `π` whose kernel contains every proper subrepresentation.
So `π` is the unique irreducible quotient of the standard module and the
maximal semisimple quotient of the standard module is `π`, the Langlands
quotient property that the proof of part 1 uses. The condition quantifies over
subrepresentations rather than over irreducible quotients, so it does not fix a
universe for the quotients.

### `StarMaps.TopStages`

`T : M.TopStages` records the staged coordinates in which the source computes
$R(w_u')$. A section of the top induction becomes, through the injective linear
map `T.view`, a function on the ambient group with values in `T.U ⊗ T.Y`, where
`T.U` is the space of the general linear part and `T.Y` is a smooth
representation of the group of the tempered residual member (the middle stage,
$V^{(0)}$ in the source). The map `T.ι : τ → T.Y` is an intertwining inclusion of
$\tau$. Sections of the selected standard module have values in `T.U ⊗ τ`
through `T.viewStd`, and `T.viewInto` says that `M.into` corresponds to
`id ⊗ T.ι` on values. `T.viewTop` says that `M.top` acts on values by
`T.glOp ⊗ T.midOp`, an operator on the general linear part tensored with an
intertwining operator on the middle stage. This is the decomposition
$R(w_u')=R(w_t)\circ\dots\circ R(w_1)\circ R(w_{u_0})$ in the source, where the
factors $R(w_i)$ are induced from general linear groups and $R(w_{u_0})$ is
induced from the middle stage. The universe of `T.U` and of the carrier of
`T.Y` is a separate parameter.

## `SelectedStandardStatement`

For all `D`, `M` and `C : MainDiagram.Column M.P₂ D.I` with
`M.vertical = C.vertical`, the statement assumes the following, each an input
cited in the source's proof, and concludes `M.Specialization`.

* `D.LargestProper`, as above.
* `∃ v, C.reorder (M.into v) ≠ 0`: $R(w_2)$ is nonzero on the selected standard
  module.
* `HasJordanHolderMultiplicity (Rep.of D.std.act) D.π.obj 1`: the Langlands
  quotient occurs once in its standard module (A. Borel and N. Wallach,
  *Continuous cohomology, discrete subgroups, and representations of reductive
  groups*, Chapter XI, Lemma 2.13).
* A subrepresentation `S` of the top induction complementary to the range of
  `M.into`, with `HasJordanHolderMultiplicity (Rep.of S.toRepresentation) D.π.obj 0`.
  When $2\beta+1$ is odd, $I_{P_2}(\pi_{M_2})$ is the direct sum of two standard
  modules and, by the Jacquet module computation in the source, $\pi$ occurs only
  in the selected one; when the top induction is the standard module itself,
  `S = ⊥`.
* For every `m`, if `π` occurs `m` times in a composition series of `M.P₂` then
  it occurs `m` times in one of `C.P₁`: the two inductions have the same
  Jordan–Hölder series.
* For every `T : M.TopStages` with `T.glOp = 1`, with `T.midOp = 1` when `D.b` is
  even, and with `T.midOp (T.ι x) = D.residualValue • T.ι x` for all `x` when
  `D.b` is odd, the conclusion holds. The first condition is Theorem 3.5.1 of the
  source for the general linear factors, combined with multiplicativity of the
  normalized intertwining operators. At even length the middle stage is
  $W_0^{(0)}$ and $w_{u_0}$ is trivial. At odd length the condition is the local
  intertwining relation (LIR) for the tempered representation $\tau$, with the
  pairing of the same packet input that defines `D.residualValue`.

None of these assumptions mentions the image of `M.vertical ∘ M.into` or the
action of `M.top` on the range of `M.into`; those are the conclusions.

The source also uses that $I_P(\pi_M)$ is semisimple, being a unitary
induction. The statement does not assume this: the retraction of `D.incl` that
`StarData` carries already splits off the distinguished copy of $\pi$ as a
direct summand of `D.I`, and that splitting is all the argument for part 1
needs.

## How the conclusion follows in the source

For part 1, the multiplicity assumptions give that $\pi$ occurs once in
$I_{P_2}(\pi_{M_2})$ and hence once in $I_{P_1}(\pi_{M_1})$. Semisimplicity of
$I_P(\pi_M)$ makes the image of $R(w_1)\circ R(w_2)$ on the standard module
isomorphic to a subrepresentation of the maximal semisimple quotient $\pi$ of
the standard module, so it is $\pi$ or zero. If it
were zero, $\pi$ would occur in the image of $R(w_2)$, hence in the kernel of
$R(w_1)$, and also in $I_P(\pi_M)$, giving multiplicity at least two in
$I_{P_1}(\pi_{M_1})$. For parts 2 and 3, the operator on values is
`1 ⊗ T.midOp`, which acts on `id ⊗ T.ι` by `1` or by `D.residualValue`, and
`T.view` is injective.
