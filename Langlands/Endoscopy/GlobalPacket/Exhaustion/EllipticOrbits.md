# The ordinary elliptic count over endoscopic lifts

`EllipticOrbits` isolates the finite count in Arthur, *The Endoscopic
Classification of Representations*, §4.4, pp. 191–198, (4.4.3)–(4.4.8)
and Lemma 4.4.1, and Mok, *Endoscopic Classification of Representations of
Quasi-Split Unitary Groups*, arXiv:1206.0882v5, §5.6, pp. 125–127,
(5.6.13)–(5.6.24). The specialization is to an ordinary group with
$|\kappa_G|=1$ and a finite abelian barred centralizer $\Gamma$. In this
case a barred element is a whole connected component and conjugation by
the barred group fixes it. The count includes the ambient contribution
when its stable value is expanded as in Arthur (4.4.9)–(4.4.10).

For each datum $j$, an outer group $A_j$ acts on its finite set of lifts.
The hypotheses give a bijection from the disjoint union of orbit sets to
$C\times\Gamma$, where $C$ counts ambient parameter copies. The map
`proj` from $\Gamma$ onto the stabilizer of a lift $p$ has kernel of
order $z_j d_{j,p}$. Here `center` stands for the order $z_j$ of the
relative fixed dual centre and `parts` for the order $d_{j,p}$ of the
endoscopic parameter component group. These identifications and the
orders are inputs. The module does not construct the endoscopic data.

`orders` uses the first isomorphism theorem and orbit–stabilizer to give

$$
|A_j|z_j d_{j,p}=|A_jp|\,|\Gamma|.
$$

Consequently the weight $(z_j|A_j|)^{-1}$ times $d_{j,p}^{-1}$ equals
$|A_jp|^{-1}|\Gamma|^{-1}$. `regroup` decomposes the sum into orbits.
For a function of the associated barred element, the inverse orbit size
cancels on each orbit. Summing over the bijection leaves the component
average multiplied by $|C|$.

`project` applies this to $\epsilon(s_0+s)Z(s_0+s)$, where $s_0$ is the
distinguished component. Translation permutes the group. The assumption
$2s=0$ gives $\epsilon(s)=\epsilon(-s)$, the convention in `projectedTrace`.
Identifying a stable sign and a transferred distribution with these two
factors requires separate character identities.
