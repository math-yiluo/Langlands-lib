# Proof of the endoscopic link

`LinkExpansion.endoscopicLink` proves `LinkExpansion.EndoscopicLinkStatement`
as the pair of `regroup`, which is the first component `RegroupStatement`, and
`transferLink`, which deduces `TransferLinkStatement` from the ordinary link
`CompactSystem.LinkStatement` of VIII.1.9(3). The argument follows
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.4.1(i), pp. 970–972, in the coordinates of the statement.

`split_weight` factors the endoscopic weights through the intermediate datum:
$\varepsilon(P,m,d) = \varepsilon(Q,m,n)\,\varepsilon(P,n,d)$, where
$\varepsilon$ is `Weighted.endoscopicFactor`, $Q$ holds and $n \neq 0$. When
the ambient datum is nonelliptic ($\neg P$) both sides vanish. When it is
elliptic the identity is $(m/n)(n/d) = m/d$, which only cancels the nonzero
intermediate centre index $n$. Neither $m$ nor $d$ needs to be nonzero.

`regroup` moves the sum over Levis to the outside. At each Levi it partitions
the ambient parameters into the fibres of the projection `R.D.project l`. A
nonelliptic projected datum gives zero on both sides. For an elliptic one,
`Assembles` expands the transfer of the assembled class over the fibre.
Linearity of the stable form `R.S l b` and `split_weight` (with the nonzero
index `R.index_ne`) then identify the summands one by one with the ambient
weights given by `R.weight`.

`Principal.link` applies the ordinary link VIII.1.9(3) to the data of
`Principal` at the top element `⊤` of the Levi order, which is the ambient
group. Since every Levi lies below `⊤`, the filtered sum is the sum over all
of `L`. Above the bottom it substitutes the equality `above` of compact theta
values. At the bottom it factors the form through the stable projection given
by `stable` and substitutes the equality of the projected theta values there.

`Transferred.link` expands the compact integral at a single nonprincipal
datum by `EndoscopicFamily.compactIntegral_apply`. It substitutes the stable
expansions at the smaller groups and the lower endoscopic forms, and then
concludes by `regroup`.

Finally `transferLink` forms the linear functional on distributions given by
the sum over Levis of the evaluations at the endoscopic theta classes `θE l`.
`Weighted.singleTransfer` reduces agreement of the compact integral with this
functional on the range of `leviTransferSum E U` to agreement on each single
transfer. There the hypothesis supplies either a `Principal` datum or a
`Transferred` datum, handled by the two cases just proved.
