# Relative factors with a section for each pair

`Langlands.Endoscopy.TransferFactor.VaryingSections` uses the product in
Langlands–Shelstad, *On the definition of transfer factors* (1987), §3.7,
for quasi-split $G$, but allows the two pairs to have different sections
of the L-groups. For the formulation with fixed sections and a fixed dual
torus identification, see [the relative transfer factor](Relative.md).

## Choices for one pair

`QuasiSplitChoice F K L G H` specifies maximal tori $T$ and $T_H$, an
embedding $f:T_H\to T$, a point $\delta_H$ and the root data with bases.
It includes the $a$-data, both the field and Weil group forms of the
χ-data, $s_T$, the dual torus map $j$, the simple root homomorphisms
and the two sections `section₀` and `sectionH`. The point
`QuasiSplitChoice.image` is $f(\delta_H)$.

`IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art γH γG c` requires rational
splittings, admissibility of $f$, the equality $i_H(\delta_H)=\gamma_H$,
the conditions on the $a$-data and χ-data (including agreement via `art`),
the root datum and root subpairing conditions, and $j(s_T)=s$. It also
requires values for $\Delta_I$, $\Delta_{III_1}$ and $\Delta_{III_2}$.
The last condition uses the two sections in `c`, with the same $j$ for
both splittings. There is no separate `dualTorus_eq` condition relating
$j$ to $f$ through a fixed identification of the pinned dual torus of $H$.

## Product and quotient

`deltaZero D q a₀ dsc pair v γG c` is the product
$\Delta_I\Delta_{II}\Delta_{III_1}\Delta_{III_2}\Delta_{IV}$.
The choices share the simply connected cover retained by `choiceWithTorus`,
the splitting `dsc`, the `TorusPairingFamily` input `pair` and the absolute
value `v`.
For a second pair with choices `c'`, put

$$
 r=\frac{\Delta_0(\gamma_H,\gamma_G;c)}
          {\Delta_0(\bar\gamma_H,\bar\gamma_G;c')}.
$$

`IsRelativeFactorValue` asks for such a quotient for **some** compatible
choices `c` and `c'`. `IsTransferFactorAt` requires
$\Delta(\gamma_H,\gamma_G)=\Delta(\bar\gamma_H,\bar\gamma_G)\,r$
for **all** pairs and compatible choices. No result here guarantees
compatible choices for every pair or independence of the quotient. In
particular, LS Theorem 3.7.A should not be read as allowing independent
changes of the two sections here.
