# Coefficient orbital integrals on a compact central quotient

`Langlands.Representation.CompactCentralCoefficientOrbitalStatement` uses a
topological group `G` with compact quotient `Q = G/Z(G)` and a
right-invariant probability measure on the Borel sets of `Q`. A smooth
finite-dimensional irreducible complex representation `ρ` satisfies

\[
\int_Q \ell\bigl(\rho((x^{-1}\gamma x)^{-1})v\bigr)\,d\mu(xZ(G))
= \frac{\ell(v)\,\operatorname{tr}\rho(\gamma^{-1})}{\dim_{\mathbf C} V}.
\]

The proposition gives the descent and integrability of the scalar integrand
for every `γ`, `v` and smooth functional `ℓ`.

## Source and derivation

Deligne, Kazhdan and Vignéras, *Représentations des algèbres centrales simples
p-adiques* (1984), Introduction §g, printed pp. 36–37, give dimension as the
formal degree for a compact central quotient of mass one. They express
the elliptic coefficient integral in terms of this formal degree and the
conjugated character. For a finite-dimensional representation, averaging
the endomorphism
\(\rho(x)^{-1}\rho(\gamma^{-1})\rho(x)\) over `Q` gives the formula with
the same trace normalization. The endomorphism descends because central
elements commute with `γ`. Right invariance of the measure makes the
average commute with the representation. Schur's lemma makes it a scalar
endomorphism, and its trace is \(\operatorname{tr}\rho(\gamma^{-1})\).
Evaluating on `v` and applying `ℓ` gives the displayed formula.

For the units of a finite-dimensional division algebra over a local field,
`compactSpace_leftQuotient_divisionUnits` supplies compactness modulo the
centre. The character at a point is the trace in a smooth finite-dimensional
representation, as expressed by `hasCharacterValue_trace`.
