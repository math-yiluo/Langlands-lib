# Functoriality of the total ring of shifted endomorphisms

`Langlands.CategoryTheory.shiftedEnd` proves `ShiftedEndStatement` for
preadditive categories with additive integer shifts. The proof uses the
ring and ring homomorphisms constructed in `Langlands.CategoryTheory.ShiftedEnd`.

Write $\iota_i$ for the inclusion of the degree $i$ summand. The unit is
$\iota_0(1_X)$ by definition, using the identification $X\simeq X[0]$.
For $f:X\to X[i]$ and $g:X\to X[j]$, `ShiftedEnd.incl_mul` applies
`DirectSum.of_mul_of` to get
$$
\iota_i(f)\,\iota_j(g)
=\iota_{i+j}\bigl(X\xrightarrow{g} X[j]\xrightarrow{f[j]} X[i][j]
  \xrightarrow{\sim} X[i+j]\bigr).
$$
This order of composition is `g.comp f rfl` in Mathlib.

For an additive functor $F$ commuting with shifts, write
$c^F_{X,i}:F(X[i])\simeq (FX)[i]$ for its shift comparison and
$F_i(f)=c^F_{X,i}\circ F(f)$. Given $e:FX\simeq Y$, `ShiftedEnd.map_incl`
uses `DirectSum.toSemiring_of` to evaluate the induced ring map as
$$
\iota_i(f)\longmapsto \iota_i\bigl(e[i]\circ F_i(f)\circ e^{-1}\bigr).
$$
The elements $\iota_i(f)$ generate the source ring additively. Thus
`ShiftedEnd.hom_ext`, by `DirectSum.ringHom_ext`, reduces each equality
of ring maps to the following calculations on the summands.

* For the identity functor, `ShiftedHom.id_map` gives $F_i(f)=f$.
  Taking $e=1_X$ proves `ShiftedEnd.map_id`.
* For a shift-compatible natural isomorphism $\tau:F\simeq F'$,
  `ShiftedHom.map_naturality_2` and the two degree-zero composition rules give
  $F_i(f)=\tau_X^{-1}[i]\circ F'_i(f)\circ\tau_X$. Substitution changes
  the comparison for $F'$ to $e\circ\tau_X^{-1}$, proving `ShiftedEnd.map_iso`.
* For a second such functor $G$ and $d:GY\simeq Z$,
  `ShiftedHom.comp_map` gives $(G\circ F)_i(f)=G_i(F_i(f))$.
  Naturality gives $c^G_{Y,i}\circ G(e[i])=G(e)[i]\circ c^G_{FX,i}$.
  Hence applying the second ring map to the homogeneous image above gives
  the conjugation of $(G\circ F)_i(f)$ by $d\circ G(e)$, as required for
  `ShiftedEnd.map_comp`.
