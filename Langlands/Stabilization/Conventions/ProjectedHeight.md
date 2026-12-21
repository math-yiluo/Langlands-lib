# Recovering the spectral height from the Levi pairing

`Langlands.Stabilization.Conventions.ProjectedHeightStatement` identifies
an element of the fixed height space by all its invariant character
coordinates. It applies to the `Datum` of
`Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete` on a connected
reductive group $M$ over a number field $k$. The algebraic automorphism
$\delta$ must induce the datum's automorphism $\theta$ on adelic points.
No compatibility of measures enters this comparison.

## Projection and the translated point

Use $D=\operatorname{Hom}(X^*_k(M),\mathbb R)$ with the real dual action
$T$ of $\theta$. Write $i$ for `B.embed` and $q$ for `B.project`. The
datum includes $qi=1$, $qT=q$, $\operatorname{im}i=\ker(1-T)$ and a
positive period for $T$. For every $L\in D$ the comparison gives
$$Y=qL\quad\Longleftrightarrow\quad (iY)(\chi)=L(\chi)
\quad\text{for every }\chi\text{ fixed by }\delta^*.$$
Thus invariant character evaluations suffice to compare the projection
with the height expressed in MW coordinates. This conclusion is derived
from the datum and the actual rational character lattice.

The translated point in `Datum.height` is $ma\theta$, with $a$ the
specified adelic parameter `B.a`. By the logarithmic identity of Arthur
(2013) §3.1 the input to $q$ is $H_M(ma)=H_M(a)+H_M(m)$. In the
coordinates of MW II.1.6 and VI.1.1 this gives the second equivalence,
$$Y=\texttt{B.height}(m)\quad\Longleftrightarrow\quad
(iY)(\chi)=\texttt{mwLeviLog}(\delta,ma,\chi)
\quad\text{for every invariant }\chi.$$
Here `mwLeviLog` is the sum of the actual normalized local terms of
[LeviHeight](LeviHeight.md). For $\delta=1$ the ordinary equality is
$i(\texttt{B.height}(m))=H_M(ma)$. Taking $a=1$ as well recovers
$H_M(m)$. The twisting character of the datum does not enter these
formulas, so they also hold for the trivial character.

## Parabolic height and the centre

For the parabolic form of Arthur's convention take the Library's
`IsIwasawaCompact.height` for $p:P\to G$ and $K$. The third clause
uses maps $U\to P$, $l:M\to P$, and $r:P\to M$ with $rl=1_M$ and
$U$ unipotent. Given a factorization with factors $u$, $ma$ and
$k_0\in K$, mapping the parabolic height to $D$ by $r$ and projecting
by $q$ gives `B.height m`. The clause uses a given factorization and
does not assert existence of these algebraic maps.

MW X.5.1 p. 1205 realizes the fixed height space inside the archimedean
centre. For `Datum.lift` the comparison identifies its image with exactly
the $\theta$-fixed elements of the canonical positive split centre,
provided $\theta$ preserves that centre. This identifies the subgroup.
The scale of Haar measure on it is a separate choice.

## Sources

- Arthur, *The endoscopic classification of representations*, §3.1 pp. 121–122, 124, $H_M$ and $H_P$. `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
- Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I, II.1.6 p. 197 and IV.1.1 p. 424, invariant characters and local heights. `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
- Mœglin–Waldspurger, vol. II, VI.1.1 pp. 592–593 and X.5.1 pp. 1204–1206, global projection and spectral centre. `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
