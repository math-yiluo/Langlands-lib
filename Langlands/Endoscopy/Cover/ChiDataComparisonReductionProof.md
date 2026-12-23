# Proof of the reduction of the χ-data comparison

`chiDataComparisonReduction` proves `ChiDataComparisonReductionStatement`: the seven
statements listed in `Cover.ChiDataComparisonReduction` imply `ChiDataComparisonStatement`.
The work is in `chiComparisonLaw_of_laws`, which derives `ChiComparisonLaw` for a fixed
canonical map from the specialized laws: `CharacterFormulas` and `ParameterFormulas` of the
cover datum, `RootChiFormulas`, `PinnedProductLaw`, `CanonicalEmbeddingLaw`, the
compatibility `ZetaCompatibility` for every ordinary torus correspondence satisfying
`IsOrdinaryTorusLLC` and `IsInductionCompatible`, and the conversion of χ-data on the roots
to χ-data of the cover datum. The final theorem instantiates these from the seven
statements; `exists_isCanonicalEmbedding` supplies the base gauge and canonical map.

Write the canonical map as $f(z,w)=(j(z)\,a(w)s(w),w)$ with $a$ the pinned lift, as in
`IsCanonicalEmbedding`. The clauses of the law are proved as follows; the lemmas cited are
in `Cover.ChiComparisonWitness`.

1. Representatives exist, and the genuine character $\theta_\chi$ exists and is unique, by
   `ParameterFormulas` and `CharacterFormulas`.
2. Twists. For representatives $A$, `ParameterFormulas` gives a parameter lift $\varphi$
   with left values $r_p^A$, and `CanonicalEmbeddingLaw` gives its twist isomorphism $e$;
   the twist is $\xi=f\circ e$. Every correspondence satisfying
   `TitsSystem.IsCorrespondence` sends $\theta_\chi$ to the class of a lift with the same
   left values, which equals $\varphi$ by `parameterLift_ext`. Uniqueness is
   `IsChiTwist.unique`.
3. From twists to classical embeddings. By `IsChiTwist.apply` the twist has Weil matrix
   $c(w)=j(r_p^A(w))\,a(w)s(w)$. `RootChiFormulas` matches $A$ with LS transversals
   $(\Lambda,S,v_0,v_1)$ whose cochain is $j(r_p^A)$, gives the Weil χ-datum condition,
   and $a(w)$ is a Galois–Weyl twist representative. So $c$ satisfies `IsChiEmbedding`.
4. From classical embeddings to twists. A classical $c$ comes with transversals, which
   `RootChiFormulas` matches with representatives $A$ having the same cochain. Its Tits
   factor equals $a(w)$ by `pinnedLift_apply_eq`, so $c$ is the Weil matrix of the twist
   for $A$. This holds for every classical witness, without a choice of preferred
   transversals.
5. Conjugacy. For representatives $A,B$, `ParameterFormulas` with the same gauge on both
   sides gives $\alpha$ with $r_p^B(w)=\alpha\,r_p^A(w)\,({}^{w}\alpha)^{-1}$, the gauge
   correction being trivial by `CoverDatum.gaugeChange_self`. With `pinnedLift_conj` and
   commutativity of $j(\widehat T)$ this makes the twist for $B$ the conjugate of the twist
   for $A$ by $(j(\alpha),1)$, checked at each point `weilPoint 1 q t w`.
6. Change of χ-data. `CharacterFormulas` makes $\zeta=\chi'/\chi$ continuous ζ-data with
   a unique ordinary character $\delta$ and gives $\theta_{\chi'}=\theta_\chi\cdot
   (\delta\circ\pi)$. `ParameterFormulas` gives the ordinary cocycle $z$ with values the
   orbit product of $\zeta$, and $r_p^A$ for $\chi\zeta=\chi'$ equal to $r_p^A$ for
   $\chi$ times $z$. `ZetaCompatibility` and the uniqueness of $\delta$ give $M(z)=\delta$.
   Comparing values with `IsChiTwist.apply` gives LS (2.6.3).

The proof uses no transfer factor and no independence of choices.
