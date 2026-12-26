# Global limit after finite changes of the local elements

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.10, printed pp. 868–871, prove $\delta_j[d_V,h]=\omega(h)$. With $d$ and $j$ fixed as there, $\delta_j$ is the limit at $V$ of the ratio of the original transfer factor to the descended one. Outside $V$ the ratio of normalized factors is in the **opposite order**. Writing $N_w$ for that ratio, $II_w$ for the ratio of the second factors in the original order and $I,\bar I$ for the two global $\Delta_{\rm imp}$, the decomposition on p. 869 is

$$
\mathrm{ratio}(a)=\Big(\prod_w II_w(a)\Big) I(a)\bar I(a)^{-1}\prod_{w\notin V}N_w.
$$

`DescentLimitStatement` gives the limit calculation with the following explicit inputs.

* `TransferPerturbation` uses a common finite enlargement $S$ of $V$ and the places under the character control sets of `DescentChiProduct`. It plays the role of $V''$ on pp. 869–870. The tuple of matching arguments at $w$ ranges over `Z w`. A `Good` choice agrees with the initial tuple off $S\setminus V$ and is admissible outside $V$. At $w\in S\setminus V$, admissibility and both equalities $N_w=\omega(h_w)$ and $II_w=\ell_w$ hold eventually for the same nontrivial local filter. The latter equalities express the sufficiently close choices used in (3) and (4). Off $S$ both original ratios at the initial tuple and the character values equal one.
* At $V$ the supplied limits of $II_w$ are $\ell_w=\prod_j\prod_{b\mid w}\chi_{j,b}(c_j)$, indexed here by global root orbits. Each character is evaluated on projections of a principal idele. All ratios take values in $\mathbf C^\times$.
* For admissible choices, the decomposition holds eventually. The two global factors have limits given by the inverse pairings of VII.6.10, p. 870. The cycles and the lifts of `DescentTransport` may depend on the choice. Duality and $p_1(p(j))=\bar s$ are hypotheses. The original ratio has limit $\delta$ along a nontrivial filter.

The conclusion supplies one choice working simultaneously for the outside normalization and the full product limit in (4), and gives $\delta=\prod_{w\notin V}\omega(h_w)$. `outside` extends the factors by one at $V$. In this application `ω w` denotes the local **value** $\omega(h_w)$. The interpretation as $\omega(h)$ uses the outside components of $h$ and the trivial components at $V$. This conditional calculation leaves the construction of the geometric data, the local comparisons, the global decomposition and the individual pairing limits to their respective arithmetic arguments.
