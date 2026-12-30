# A character and parameter calculation on the full torus cover

`Langlands.Endoscopy.Cover.LeviCharacterCalculationStatement` isolates the
calculation at the end of the proof of Theorem 4.7.1 in Fintzen–Kaletha,
arXiv:2611.31396v1, §4.7, p. 66. The torus conventions are those of Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J. Math.
**148** (2026), Theorem 3.4.3 and its proof, pp. 1244–1246, §4.1 and
Remark 6.4.6, pp. 1284–1285.

## Use with an internal splitting

Take `D` for the full roots of the torus $S$ in $G$. In the application
$M=G^0$. Use `U` for the cover of $S(F)$ from the internal roots in $M$
and `V` for that from the complement. Write $m(x,y)$ for the image of a
pair over the same $a\in S(F)$ in the full cover. Let $g$ be the genuine
lift from `V` to the Levi cover, and $\beta$ the genuine character there.
The inputs from the Baer comparison and unramified splitting are

$$\chi_S(m(x,y))=\alpha(x)\,\beta(g(y)),\qquad \alpha(s(a))=1,$$

where $s$ splits `U` and $\chi_S$ is `θS` in Lean. For example, the internal
character and section have the normalization of `UnramifiedChiStatement`.
The calculation only uses the indicated identities, preservation of the base
by $m$ and of the signs by $g$, and the group and cover hypotheses. The
splitting can therefore be supplied in any case where these hold.

Let $z$ be an ordinary torus cocycle and $\theta'=M(z)$ its ordinary
character, where the Lean variable `M` denotes the ordinary character map.
There is a unique genuine character $\theta$ on the full cover satisfying

$$\theta(m(s(a),y))=\theta'(a)\,\beta(g(y))\qquad (a=p_V(y)).$$

Indeed, the comparison determines its value at one point in each fibre,
since $p_V$ is onto. Every other point in that fibre differs by a kernel
sign. Thus the comparison is enough to obtain the global identity
$\theta=(\theta'\circ p_D)\chi_S$. On arbitrary pairs the value is
$\theta'(a)\alpha(x)\beta(g(y))$.

## Composition

Assume `C.IsCorrespondence` and `IsChiTwist` for the chosen representatives
of the covered and classical embeddings $f$ and $\xi$. These are the laws
used in `genuineCorrespondence` and `chiDataComparison`. The parameter lift
$\psi$ representing $\theta$ has dual coordinate $r_{p,\chi}(w)z(w)$, and

$$\xi(z(w),w)=f(r_{p,\chi}(w)z(w),w).$$

The equality is pointwise for this choice of lift. It follows by applying
the parameter twist to the ordinary point and commuting the two factors
in the dual torus. Lean states the evaluation criterion equivalently as the
conjunction of the global formula, the pair formula and existence of this
parameter representative. Neither the construction of the supercuspidal
representation nor a correspondence for that representation is an input
or a conclusion.
