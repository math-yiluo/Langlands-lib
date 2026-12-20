# Left cuspidal derivatives of doubled translates

`MixedPointsStatement` describes a calculation on a single cuspidal line motivated by the two Jacquet calculations in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Lemma 7.1.3, pp. 121–122, and the appeal to that argument in §7.6. It is a separate formulation using the unmatched endings in the Mœglin–Waldspurger algorithm. It concerns highest left derivatives of GL Langlands heads. Passing between these derivatives and Jacquet modules of classical groups requires additional arguments.

Write the cuspidals on the line as $\rho|\cdot|^{x+y}$ for integral $y$. For an integer $c$ and a natural number $r$, `doubled c r` is the sum of two copies of each point segment at $c,c+1,\ldots,c+r-1$. For the negative Langlands data in the application, take $x+c=-\alpha$ and $r=\lfloor(2\alpha+1)/2\rfloor$.

For two multisegments $a,b$, `Highest` means that any Langlands head classes of $a$ and $b$ satisfy `LDrel` with the specified coordinate and multiplicity. Thus the former has a representative embedding into the induction of the indicated power of the cuspidal and a reduced representative of the latter. This uses the classes and realizations in `Langlands.MoeglinWaldspurger.Derivation`.

* At $y<c$ the highest derivative of $a+\mathrm{doubled}(c,r)$ has order the number of unmatched endings of $a$ at $y$. It shortens the unmatched segments in $a$ and retains the doubled translates. Only segments ending at $y$ and $y-1$ affect this matching.
* Suppose $0\le l\le r$ and $a$ has no unmatched ending below $c+l$. Then all its segments end at or above $c+l$, since an ending at the minimum would be unmatched. In the successive steps $0\le j<l$ the highest derivative at $c+j$ on $a+\mathrm{doubled}(c+j,r-j)$ has order two and removes just the two points there. No segment remains from the preceding coordinate to block these two endings.

The vanishing of the old unmatched endings in the second assertion is a hypothesis. The assertion includes the empty run and allows $l=r$, when no added points remain at the end.
