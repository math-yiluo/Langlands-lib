# The two applications of central projection on p. 172

`DescentProjectionStatement` applies the restricted comparison in
[StableProjection](StableProjection.md) to the two equalities after
(21) in Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§6.3, p. 172. In the notation of that page, for the fixed pair
\((s',\bar L)\), they read
\[
\begin{aligned}
s_{\mathfrak m'_\epsilon}^{\mathfrak l^\epsilon}(Y)
 &=s_{\mathfrak m'_\epsilon(s',\bar L)}^{\mathfrak l^\epsilon_{\rm SC}}
        (Y(s',\bar L)),\\
s_{\bar{\mathfrak h}}^{\bar{\mathfrak l}_{\rm sc}[\bar s']}(\bar Y)
 &=s_{\bar{\mathfrak h}(s',\bar L)}^{\bar{\mathfrak l}_{\rm sc}[\bar s']_{\rm SC}}
        (\bar Y(s',\bar L)).
\end{aligned}
\]
Each right hand Levi is the inverse image in the indicated cover.
The two statements have multiplier one. The coefficient identity
(21) is separate.

## Inputs

Use the geometric tori of §5.3, pp. 150–151. The letter `Y` in
the Lean binders denotes the original cocharacter **lattice**. The
source's argument \(Y\) is represented by the dual-number point
`x` of the geometric torus `T`. Every geometric character has
derivative of multiplicative valuation less than one on `x`.
For the regular semisimple argument this is the positive additive
valuation condition of §4.1, p. 141. There is no second positivity
hypothesis on \(\bar Y\). The numerical inputs are \(p>Ne+1\),
\(e>0\) and \(\operatorname{rank}Y\le N\). One uses \(N(G),e_F\)
as in §2.1 (1), p. 120. The torus rank is at most the dimension of
the group, bounded by \(N(G)\).

Use the faithful finite image `ρ` of the twisting action. The
identifications `eM`, `eG`, `eH` have the directions explained in
[DescentValuation](DescentValuation.md). Here the outer based data
`D` and `B` are those of the **ambient** \(L^\epsilon\) and
\(\bar L_{\rm sc}[\bar s']\). They have the same respective tori as
their Levis. Each geometric torus is identified with the torus used
for character evaluation by conjugation over \(E\). This allows a
ramified centralizer even with hyperspecial integral models. Thus
`eT` identifies the characters of `D` with those
of `T`, and `eH` identifies the characters of `B` with those of
the covering torus of the intermediate \(\bar G\), whose datum is
`G`. These identifications are integral.

## Conclusion and scope

Put \(m=\operatorname{torusEval}(x)\circ e_T\). There is a unique
pair \(v=(z,d)\) in the center and covering torus coordinates of
\(\bar G\) with
\[
 \operatorname{centralDifferential}(v)\circ e_G\circ
 \operatorname{fixedPull}(\rho)=m\circ e_M .
\]
The intermediate tangent, both its components and \(b=d\circ e_H\)
are positive. This \(b\) represents \(\bar Y\).

For `ProjectionFamily` data at \(m,b\), the conclusion on each
side is `NodeComparison` and `StableComparison`. Hence the two
displayed equalities hold with the indicated projected components,
including the proper elliptic subtractions. Each family supplies
the geometric and integral model data of
[ModelComparison](ModelComparison.md) for the induced pairs,
including regularity, Iwasawa and Haar normalization data.
The statement does not construct those models or the diagram.
The rank bounds for their tori, positive projections, translated
unit identities, quotient measure comparison, and matching of
proper terms are all conclusions of the argument. The unrestricted
reading of §5.7 is discussed in
[GLTwoObstruction](GLTwoObstruction.md).
