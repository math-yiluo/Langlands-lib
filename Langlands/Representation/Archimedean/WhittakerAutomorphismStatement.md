# Transport of continuous Whittaker functionals

`Langlands.Archimedean.WhittakerAutomorphismStatement` concerns a real Lie
group $G$, an action $\pi$ by bounded complex-linear operators on a normed
space $E$ and a smooth automorphism $\theta$ with smooth inverse. Suppose a
continuous linear equivalence $U$ satisfies
$U\pi(g)=\pi(\theta(g))U$.

The assertion gives an equivalence $T$ of the smooth vectors induced by
$U$. For any word $X$ of real tangent directions at the identity it asserts
$$
 d\pi(X)Tv = U d\pi(d\theta^{-1}X)v,
$$
where $d\theta^{-1}$ acts on each letter and the empty word acts as the
identity. If $\theta$ takes $N$ into $N'$ and $\chi'\circ\theta=\chi$ on
$N$, a continuous $(N',\chi')$-Whittaker functional pulls back along $T$
to a continuous $(N,\chi)$-Whittaker functional. Continuity here is the
finite derivative seminorm bound in `SmoothVectors`. Neither subgroup is
required to be maximal unipotent for this transport property.

This is the smooth-vector argument underlying the Whittaker extension in
Kaletha–Mezo (arXiv:2605.06922v1), §4.6, pp. 28–29, applied there to a
preserved datum. The inverse in the tangent formula comes from the orbit
map identity $\pi(g)Uv=U\pi(\theta^{-1}(g))v$. The formula extends the
conjugation calculation of `SmoothAction.iteratedLieDerivative_apply` to
an automorphism implemented by a bounded equivalence. It provides the
continuity required to apply uniqueness on the Whittaker line without a
hypothesis of continuity in the ambient norm.
