# Inertia on a transverse wall

Fix a closed point $q$ of the normalization with `SimpleWall` for the
root $\alpha_i$. Write $I$ for inertia over the quotient chart.
`inertiaSign` restricts the character `wallSign` to $I$.
Assume the ambient Weyl group order is a unit in the coefficient field.

Every nonidentity element of $I$ acts on the character lattice by the
reflection in $\alpha_i$. Indeed, `mem_base_inertia_iff` in
`DiagonalNormalizationAction` first realizes it over the cover field. Its
Weyl operator stabilizes the reduced toral point by `inertia_fixes`.
`ToralRootWall.stabilizer`, applied to the full ambient root set over the
residue field, leaves just the identity and the reflection. Injectivity
of `coverWeyl` excludes the identity. The reflection sends the chosen root
to its negative, so the character is injective and takes the value $-1$
on every nonidentity inertia element.

Assume further that the sections are transverse and the parameter does
not vanish below $q$. The two inertia groups over the quotient and cover
are trivial simultaneously, by the same description of $I$ and injectivity
of restriction of scalars. The criterion `inertia_iff_of_wall` of
`DiagonalAmbientWall` therefore gives $I=1$ exactly for $i\notin S$,
where $S$ is the endoscopic subsystem. For $i\in S$ the character identifies
$I$ bijectively with $\mathbb Z^\times$.
