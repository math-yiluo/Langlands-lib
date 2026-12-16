# Reducedness of a generically étale cameral cover: proof

`Langlands.Ngo.Hitchin.CameralReducedProof.cameralReduced` proves exactly
`Langlands.Ngo.Hitchin.CameralReducedStatement.{u}` for an arbitrary universe
`u`. The statement is the generic étaleness and reducedness part of Ngô Bảo
Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), Lemma 4.5.1 and its proof on printed p. 61, source
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`. The
theorem keeps the generality of the statement: $Y=S\times_B X$ is any integral
locally noetherian scheme, $π:T\to C$ is any finite flat map over $X$ whose
restriction over the open `rs` of $C$ is étale, and $a:Y\to C$ is any parameter
over $X$.

## Ngô's argument

Ngô's proof reads as follows. The open $U_a$ of the curve where the parameter
is regular semisimple is nonempty, hence dense. Over it the cameral cover is a
torsor under the Weyl group. Since the cover is finite flat, the direct image
of its structure sheaf is a torsion-free module over the structure sheaf of the
curve, so a cover that is generically reduced is reduced everywhere. The
statement keeps only étaleness over $U_a$, not the torsor structure, and the
Lean proof follows the same three steps for general $Y$.

## The Lean proof

Write $U$ for `regularOpen X rs a`, the preimage $a^{-1}(\mathrm{rs})$, and
$p:T\times_C Y\to Y$ for `(cameralCover X π a).hom`, the second projection of
the pullback of `π.left` along `a.left`.

**Density.** Membership of $s$ in `genericallyRegular X rs a` gives, by
`mem_genericallyRegular`, a point $y$ of $Y$ with $a(y)\in\mathrm{rs}$, so $U$
is nonempty. An integral scheme is irreducible, and a nonempty open subset of
an irreducible space is dense (Mathlib's `IsOpen.dense`).

**Étaleness over $U$.** `isPullback_restrict_pullbackSnd` shows, for arbitrary
schemes and morphisms $π:T\to C$, $a:Y\to C$ and an open `rs` of $C$, that the
restriction of the second projection $p$ over $a^{-1}(\mathrm{rs})$ is a base
change of the restriction `π ∣_ rs` along the restriction `a ∣_ rs`. The
comparison map to $π^{-1}(\mathrm{rs})$ is the lift through Mathlib's cartesian
square `isPullback_morphismRestrict π rs`. Pasting the square
`isPullback_morphismRestrict p U` with the pullback square of $π$ along $a$
shows that $p$ restricted over $U$ is the pullback of $π$ along
$U\hookrightarrow Y\to C$. This composite equals
$U\to\mathrm{rs}\hookrightarrow C$, and Mathlib's `IsPullback.of_right`
cancels the square of `π ∣_ rs`. `etale_restrict_pullbackSnd` then applies
stability of `Etale` under base change.

**Reducedness.** $Y$ is reduced because it is integral, and the open immersion
$U\hookrightarrow Y$ is dominant because $U$ is dense. Mathlib's
`IsSchemeTheoreticallyDominant.of_isDominant` makes it scheme-theoretically
dominant. It is quasi-compact because $Y$ is locally noetherian. The square
`isPullback_morphismRestrict p U` exhibits the open immersion
$p^{-1}(U)\hookrightarrow T\times_C Y$ as the base change of
$U\hookrightarrow Y$ along the flat map $p$ (flatness is the Library instance
`cameral_flat`). Mathlib's `IsSchemeTheoreticallyDominant.of_isPullback` shows
that it is again scheme-theoretically dominant, and stability of quasi-compact
morphisms under base change shows that it is quasi-compact. The open $U$ is
reduced as an open subscheme of $Y$, and the étale restriction
$p^{-1}(U)\to U$ is smooth. The Library theorem
`Langlands.AlgebraicGeometry.SmoothReducedBase.isReduced_of_smooth_of_isReduced`
therefore shows that $p^{-1}(U)$ is reduced. Finally Mathlib's
`IsSchemeTheoreticallyDominant.isReduced` shows that the target of a
quasi-compact scheme-theoretically dominant morphism from a reduced scheme is
reduced, so $T\times_C Y$ is reduced.

Scheme-theoretic dominance after flat base change is the scheme form of
Ngô's torsion-freeness step: sections of the structure sheaf of $T\times_C Y$
that vanish on $p^{-1}(U)$ vanish. Finiteness of $π$ is not used by the proof.
