# The selected standard and the middle reflection

`SelectedReflectionStatement` applies [the selected standard lemma](SelectedStandard.md)
to the normalized inductions and a single system of local packets. It gives the
image and the two actions in Lemma 6.4.3 of Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §6.4, pp. 112–114. The passage to a scalar on a
tempered summand uses §1.10, Lemma 1.10.2 and Remark 1.10.3, pp. 30–32.

## The conclusion

Let $X$ be the data of the marked standard, $M$ its operators, $i=M.\mathrm{into}$
its embedding into the top induction, and $b=X.b$. Then

$$
\operatorname{im}(M.\mathrm{vertical}\circ i)=\operatorname{im}(X.\mathrm{incl}).
$$

At even $b$, the top operator is the identity on the entire top induction.
At odd $b$ it acts on $i(v)$ by $X.\mathrm{residualValue}$, the pairing of
$\tau$ with the marked generator, using the neutral component if no generator
is marked. The range equality and the formula on $i(v)$ together are
`M.Specialization`. The result allows the top induction to be a sum of two
standards and makes no assertion about the second summand at odd length.

## Image and staged action

* `H : StarKeyData X B p` realizes the three marked packet occurrences for a
  one-block presentation of the parameter of $G$. Here $B$ is the table for
  the extension of $G$ in a local system $L$. The hypotheses `L.PacketInput G`
  and `L.TemperedInput G` use this same system.
* The vertical map is that of `C : MainDiagram.Column M.P₂ X.I`. For a
  parabolic $Q$ and subgroup $U$ one assumes `M.JacquetData Q U`,
  `M.Reordering C Q U`, and matching Jordan–Hölder factors of $P_2$ and $P_1$.
  [The image application](SelectedApplication.md) specifies the Jacquet
  filtration, induction in stages, integral and flag hypotheses in these data.
* In the faithful coordinates `T : M.TopStages`, the top map acts on values by
  `T.glOp` tensored with `T.midOp`. The GL factor is the identity, the input
  from Theorem 3.5.1 and multiplicativity in §6.4. For even $b$ the middle Weyl
  element is trivial and its operator is assumed to be the identity.

## Odd length

The residual parameter has standard degree $X.n_\tau\leq G.\mathrm{degree}$,
and its group of points is second countable. These explicit hypotheses keep
the tempered parameter within the range of the packet input and give
regularity of Haar measure. The key `H.τ` is tempered and in the same group
family as $G$ by `StarKeyData`.

`SelectedReflection.Middle` identifies the middle operator, in representation
coordinates, with a self-intertwining operator from $L$ at this residual key.
More precisely, take a presentation $q$ there, a block position $j$, a word
$z$ representing `q.reflGen j`, and an occurrence $d$ in the packet at
`q.residual`. The group equality coming from `H.residual` identifies the
action on `T.Y` with one on the group of `H.τ` via `transport`. A representation
equivalence to the induction from the class of $d$ intertwines `T.midOp`
with `selfMap` for $z$, including its extension. `SelectedReflection.Marks`
requires $X.e_\tau$ to mark an occurrence of the block `q.gl j` for good type,
and to be `none` otherwise. Equal blocks may have different positions.

The operator identification concerns the whole middle induction. The
conclusion about the image of `T.ι` follows from the distributional relation
and the tempered packet. No choice of splitting matching `T.ι` is required.
