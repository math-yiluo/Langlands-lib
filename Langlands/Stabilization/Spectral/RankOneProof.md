# Counting the two classes of the diagonal torus

`rankOne` proves `RankOneStatement` in `Langlands.Stabilization.Spectral.RankOne`. For ordinary $SL_2$, ordinary $GL_2$ and pinned twisted $GL_2$, the proof counts the rational normalizer classes and uses their determinants to single out the regular class. Its proper torus coefficient is $1/4$ in each case. The pinned twist also has a separate central factor of $1/2$.

## The signed representative

Inverse transpose commutes with the rational embedding by `Automorphic.inverseTranspose_rational`. After conjugating by the embedded signed antidiagonal $J$, the result agrees with `Endoscopy.glTwist` for the identity field automorphism. The equality $J D(t)=D(st)J$ for the two-entry diagonal matrix $D(t)$ follows entrywise from the support of $J$, with $s$ the exchange of entries. Inverse transpose replaces $t$ by $t^{-1}$ here. Both $t\mapsto st$ and $t\mapsto st^{-1}$ are involutions, proving that the rational diagonal subgroup in the adelic group is preserved in both directions. The matrix $J$ has determinant one and a nonzero off-diagonal entry.

## Exhausting the rational normalizer

Let $\Gamma$ be a subgroup between the rational images of $SL_2$ and $GL_2$, and let $T$ be its intersection with the rational diagonal subgroup. The element $d=D(2,1/2)$ belongs to $T$ and has distinct entries in every number field. If the rational image of $g$ normalizes $T$, then $g d g^{-1}=D(t)$ by injectivity of the embedding. Comparing entries of $g d = D(t)g$, a nonzero $g_{ij}$ forces $d_{jj}=t_i$. Hence each row has at most one nonzero entry. The nonvanishing determinant rules out vanishing columns. The remaining cases give either $g$ diagonal or $g J^{-1}$ diagonal, yielding the two possibilities in `normalizer_cases`.

When $\theta$ preserves $T$, the representatives $1,J$ correspond to the twisted normalizers $\theta,J\theta$. For any twisted normalizer $g\theta$, `mul_inv_mem_rationalNormalizer` applied to $\theta$ and $g\theta$ gives an ordinary normalizer $g$. The preceding alternatives therefore exhaust the quotient by left multiplication by $T$. The two determinants distinguish these classes. `nat_card_twistedClass` identifies the cardinality two with the rational Weyl index. Since the first determinant vanishes, every regular class is the second one.

## Determinants and weights

For $GL_2$ the diagonal line is proper because it omits $(1,0)$. The exchange $s$ acts by negation on the one-dimensional quotient. The determinant identities from `ProperLevi.Weight` give $0,-2$ for $1,s$ and again $0,-2$ for $-s,-1$, in each case after subtracting the identity. In the pinned case the action of $\theta$ is $-s$, so the regular element $J\theta$ acts by $s(-s)=-1$. For $SL_2$ the subspace divided out is zero in a one-dimensional space, and `quotientDet_eq_pow` computes the determinants of zero and multiplication by $-2$ on the line.

The proof evaluates `LeviDatum.coefficient` using the rational index just computed. It also counts the trivial subgroup and the permutation group on two letters to compare the two expressions
$$
  w(T)^{-1}|\det(u-1)|^{-1}
    = \frac{|\{1\}|}{|S_2|}\,|-2|^{-1}
    = \frac14.
$$

On the diagonal line the pinned twist acts by negation. The map $1-(-1)$ has zero kernel and acts by $2$ on the one-dimensional quotient, giving inverse absolute determinant $1/2$ in `central`.

## Source conventions

Arthur, *The Endoscopic Classification of Representations*, §3.1, (3.1.1), p. 124 (`arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`), gives the Weyl ratio $|W_0^T|/|W_0^G|$ and the inverse absolute determinant on the relative space.

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1204–1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`), describe regular twisted normalizers on p. 1204, the determinant on $\mathfrak a_M/\mathfrak a_G$ on p. 1205 and the separate central normalization on p. 1206. Page 1205 prints $w(M)$ as the multiplier, which would give $1$ here. The Library uses the reciprocal $w(M)^{-1}$ from the orbit count explained in [ProperLevi.Weight](../../TraceFormula/TwistedDiscrete/ProperLevi/Weight.md).
