# Good summand occurrences and determinant quotients

In `Langlands.Endoscopy.Packet`, `GoodFamily ι` records the finite list of
occurrences in the good part of an A-parameter, indexed by any finite type
`ι`. Its positive dimensions are the dimensions of the entire summands
$\phi_i\boxtimes S_{d_i}$. Its setoid `iso` represents isomorphism of these
summands. Only the implication from isomorphism to equality of dimensions
is required. The decomposition and the interpretation of the setoid are inputs.

## From occurrences to presentations

Over $k=\mathbf F_2$, `A ι` is $k^\iota$, a model for the finite direct sum
$A_\psi$. The vector `e i` belongs to occurrence $i$ even if its summand
occurs elsewhere. The all-ones vector `z ι` is the sum of these basis vectors.
`arthurElement d` is $s_\psi$ in (ECR1), the indicator of the indices with
even **Arthur factor** dimension $d_i$. The caller supplies these dimensions
separately. They need not have the parity of the whole summands.

For `F : GoodFamily ι`, `F.det` sums the coordinates weighted by `F.dim`
modulo two, and `F.plus` is its kernel $A^+$. `F.relations` is the span $A^0$
of $e_i+e_j$ with $i\sim j$. Each generator has determinant zero by equality of
the two dimensions. Put $R=A^0+kz_\psi$, called `F.centralRelations`.
`F.Reduced` is $A/A^0$ and `F.Full` is the quotient $\mathcal A_\psi=A/R$
used for the pairing in §1.6.

| Group and parity in §1.5 | Presentation | Lean type |
| --- | --- | --- |
| Odd special orthogonal, all dimensions even | $A/R$ | `F.Full` |
| Symplectic, $\det z_\psi=1$ | $A^+/A^0$ | `F.Sp` |
| Even orthogonal, centralizer in the connected dual group, $\det z_\psi=0$ | $A^+/R$ | `F.SOEven hz` |
| Even orthogonal, centralizer in the full orthogonal group, $\det z_\psi=0$ | $A/R$ | `F.OEven hz` |
| Unitary | $A/R$ | `F.Full` |

Here `hz` witnesses $\det z_\psi=0$. The denominators inside $A^+$ use
inverse images along the inclusion. `F.spMap` and `F.evenMap hz` send a
representative to its class in $A/R$. The first map is defined regardless
of parity. `F.evenDet hz` lifts the determinant to $A/R$ by checking its
vanishing on the displayed generators of $R$. These are the finite
presentations in the source. The identifications with centralizer component
groups require separate results.

## Coordinates indexed by isomorphism classes

`F.Class` is the quotient of `ι` by `F.iso`. In `F.collapse x` the coordinate
at $c$ is the sum of $x_i$ over `F.classOf i = c`. `F.classParity` counts
the same fibers modulo two, and `F.classDet` weights classes by the common
dimension `F.classDim`. These auxiliary definitions express the effect of
the relations in §1.5 in coordinates, since imposing $e_i+e_j=0$ identifies
the two generators over $k$.

## Source

AGIKMS §1.5, pp. 20–21 (good part, generators and the four cases), and
§1.6, p. 21 (common quotient and the element in (ECR1)).
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3`, folder SHA-256
`f6f6af43b252725eb21cf10016a5b2017d52f439438f66f0df99aebc883c2042`,
`Atobe-Gan-Ichino-Kaletha-Minguez-Shin--Local intertwining relations and co-tempered A-packets--2024.pdf`,
PDF SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
