# Central translations of ordinary level tests

Arthur, *A stable trace formula I*, §1, pp. 13–15, §2, pp. 24–26,
and §3, pp. 38–39, uses tests on the local height subgroup with
prescribed central character, extended by the unit away from the
chosen places and obtained by central projection from the norm-one
group. This module derives a translation formula for that space,
useful for distinguishing spectral classes by their action on the
centre.

`LevelTranslations.centre` is the intersection of the local height
subgroup with the centre of the full group at the chosen places.
It can be larger than the subgroup on which the character is
prescribed. `translate` is the linear endomorphism
$T_z f(y)=f(zy)$, for a group scheme smooth of the given relative
dimension with the level measures in `LevelCharacter`.

## Preservation of the space

The map `levelInclusion` in [LevelSlice](LevelSlice.md) inserts $z$ into
the adeles by taking the identity at the remaining places. This insertion
commutes with every adelic point by the product decomposition. It leaves the outside factor of extension unchanged.
Membership of the local component in the height subgroup is also
unchanged, so translation commutes with extension by zero.

Write $t$ for the inserted point. Choose $a$ in the prescribed adelic
central subgroup with $u=at$ of height zero. If $g$ is a norm-one
lift of the extended test, `lift_translate` uses
\[
                 x\longmapsto \zeta(a)\,g(ux).
\]
This belongs to the norm-one Hecke space by central translation.
`project_translate` commutes $u$ past the integration variable on
each central fibre, using the same height correction in the two
integrals. The factor $\zeta(a)$ cancels the inverse character from
translating the projection by $a$. The resulting projection is
exactly the extension of $T_z f$.

Locally, a compact lift of $f$ translates to a compact lift of
$T_z f$ because $z$ commutes with the centre used in the projection.
This gives the continuous test condition and compact support modulo
that centre. Both constructions use the original central measures.

## Trace formula

For a unitary class $\pi$ traceable on the level space, `phase` is its
scalar character $\omega_\pi$ on the above intersection. By the local
compact lift and left invariance of Haar measure, `trace_translate`
gives
\[
      \operatorname{tr}\pi(T_z f)=
      \omega_\pi(z)^{-1}\operatorname{tr}\pi(f).
\]
The inverse comes from the choice of $zy$ in the definition of
translation. Only classes with different characters on this
intersection can be distinguished by these scalars alone.
