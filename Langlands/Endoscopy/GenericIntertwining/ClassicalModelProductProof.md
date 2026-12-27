# Products of normalized Weyl operators on the p-adic matrix models

`classicalModelProduct` proves
[`ClassicalModelProductStatement`](ClassicalModelProductStatement.md) at one
parameter. For prescribed lifts $r,s,t$ of $a,b,ba$, respectively, the
identity is
$$
R_t(\pi) = \iota_{\mathrm{pr}} \circ R_s(r\pi) \circ R_r(\pi).
$$
With `B = J.factors R C.e C.ε C.system C.μ C.Φ`, the operators $R_r,R_s,R_t$
use `B.first`, `B.second` and `B.direct`, respectively. The final map
$\iota_{\mathrm{pr}}$ is `D''.map (pr.cast π)`. It identifies the induced
representations for $s(r\pi)$ and $t\pi$ by the identity on section values.

## From the matrices to the prescribed product

`modelProduct_of_geometry` starts with realizations of the three Levi levels
over the field $F_0$ of the group. The last two give standardness of $M$ and
$N$. For $L$, [`ClassicalFrame.restrict`](ClassicalFrameRestrictionProof.md)
restricts the source cocharacters
along `E.field → F₀`, giving a realization $h'$ over the field used for the
local factors.

The matrix equalities in the three `Frame.Pinned` hypotheses allow
[`ClassicalTits.productLaw`](../Classical/TitsProductProof.md) to be applied
to the given lifts. It yields a correction $q$ whose cocharacter $x$ is the
sum of the coroots for positive roots sent negative by $a$ and back to
positive by $ba$. With $x(-1)$ evaluated using $h'$, the two product
conventions are
$$
\widetilde{s}\,\widetilde{r}=\widetilde{t}\,x(-1),
\qquad
\widetilde{t}=\widetilde{s}\,\widetilde{r}\,z.
$$
Thus $x(-1)=z^{-1}$, where $z$ is the discrepancy in `LiftProduct`.
Left cancellation determines $z$ uniquely. The remaining fields of the
product are proofs, so `product_unique` identifies `q.p` with the supplied
`pr`. Substitution puts both the conjugation hypothesis and the final cast
in the form needed by the operator theorem.

## Central action and composition

For each split central cocharacter $y$,
[`GLBlocks.Occurs.central`](PadicParameterRealizationProof.md) uses
irreducibility and the given nonzero GL occurrences to obtain
$\pi(y(-1))v=\tau(y)v$. Rewriting with `J.torus = τ` supplies exactly the
central character comparison for [`classicalProduct`](ClassicalProductProof.md).
The parameter is already given. Its other compatibility equations specify
the subpairs, pinning and splitting and require no further construction here.

`classicalProduct` uses the weight and reduced-root paths and the correction
$q$ to give the cocycle for the scaled left translations. Same-Levi
multiplicativity factors the direct same-Levi operator through `r.pullback`.
Conjugation then moves the second same-Levi map past the first translation,
which is why the second normalized operator acts on $r\pi$.

## Specialization to the four families

Each row supplies the three realizations used by `modelProduct_of_geometry`.

| Matrix model | Geometry theorem | Level data |
| --- | --- | --- |
| Split symplectic and odd special orthogonal | `BC.geometry` | Three cut sequences |
| Quasi-split unitary, either parity | `Unitary.geometry` | Three cut sequences |
| Even special orthogonal | `Even.geometry` | Three standard flags |
| Full even orthogonal | `Even.fullGeometry` | Three standard flags and the three full Levi equalities |

In the last three rows the algebra map to the splitting field is the
composite through $F_0$. `ClassicalFrame.compositeTower` supplies its scalar
tower. In the full orthogonal case the lifts already transport the full
Levis. The equalities for the parabolic and unipotent subgroups remain in
the statement, while the geometry theorem needs only the Levi equalities.

## Source and scope

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Proposition 1.7.2 (p. 25), §A.6 (pp. 151–156), especially the composition
on pp. 151–152 and the central element on p. 153 in the proof of Lemma A.6.1.
The source treats irreducible tempered representations. This p-adic formula
takes the parameter data, GL occurrences and the two indicated same-Levi
identities as hypotheses. It requires no separate temperedness argument
and makes no assertion about continuation in the parameter.

The PDF has source ID `agikms-2410-13504-v3-pdf` and SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
