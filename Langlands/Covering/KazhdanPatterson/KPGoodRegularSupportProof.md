# Proof of the centralizer criterion for regular support

`kpGoodRegularSupport` proves [`KPGoodRegularSupportStatement`](KPGoodRegularSupportStatement.md),
the necessity direction of the proposition in Flicker and Kazhdan,
*Metaplectic correspondence*, §3, pp. 59–60. The proof uses restriction
of scalars and the radical of a family of Steinberg symbols.

Write $H$ for the Hilbert pairing in either sign convention. By
`hilbertParameter_skew` and `kpHilbertPairing_steinberg`, the prescribed
kernel character extends to `KPCommutatorData` in all ranks via `extend`.
`extend_cocycle` identifies the cocycle in the original rank. Let $B$
denote the adjusted commutator of this system.

For a finite extension $E/F$, use `fieldSymbol E` to restrict $B$ to
multiplication matrices for $E^\times$. Over $F$ this gives $H^{-1}$,
whose left radical consists of $n$th powers by `hilbertParameter_radical`.
The projection formula `fieldPairing_norm` supplies the compatibility
required by `normCompatibleSteinbergRadical`, hence trivial pairing on
the left implies being an $n$th power over every finite extension.
The [regular matrix argument](KPRegularRadical.md) now applies.

Let $g$ be the projection of a good regular element and put
$a=(\det g)^{2c+1}$. On any commuting pair $g,y$ the cocycle ratio
for the twisted cover is
$$
B(g,y) H(a,\det y).
$$
Indeed the determinant twist contributes two factors of
$H(\det g,\det y)^c$ by skew symmetry, and undoing the adjustment
contributes one more copy of $H(\det g,\det y)$. Goodness makes the
ratio one. The scalar formula gives $B(a^{-1}I,y)=H(a,\det y)$.
Thus $a^{-1}g$ pairs trivially with its centralizer, which equals that
of $g$. It remains regular semisimple by `isRegularSemisimple_scalar_mul`.
The theorem `regular_root` gives $x^n=a^{-1}g$.

Finally $\det g=\det(aI)(\det x)^n$. The factor $(\det x)^n$ pairs
trivially under $H$ since its values lie in $\mu_n$. In the ratio
formula for $aI,y$ we may therefore replace
$H((\det(aI))^{2c+1},\det y)$ by $H(a,\det y)$, which cancels
$B(aI,y)$ for every $y$. The section lift of $aI$ is central by
`mem_center_iff_centralCommutatorCharacter`, as required.
