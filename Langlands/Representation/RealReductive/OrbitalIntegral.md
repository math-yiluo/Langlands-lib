# Semisimple elements and ordinary orbital integrals

In `Langlands.Representation.RealReductive.OrbitalIntegral`, let
`R : RealReductiveGroup 𝔸 G` and write `⁰G` for `R.zeroGroup`.
`R.IsSemisimple γ` applies Mathlib's `Module.End.IsSemisimple` to the real
linear operator \(L_u : a \mapsto ua\) on `𝔸`, where \(u = R.\mathrm{toUnits}(\gamma)\).
This uses the faithful left regular realization of the ambient units in
the general linear group of `𝔸`. Evaluation at \(1\) recovers \(u\) from
\(L_u\), so the annihilating real polynomials of \(u\) and \(L_u\) coincide.
Wallach's linear realization in *Real Reductive Groups I*, §2.1.1, p. 42,
gives the setting for this matrix semisimplicity criterion.

For \(\gamma \in {}^0G\), write \(H_\gamma = Z_{{}^0G}(\gamma)\).
The module uses `twistedCentralizer (MonoidHom.id R.zeroGroup) γ` for
\(H_\gamma\). The Borel structures come from the topology of `⁰G`, the
centralizer subspace topology, and the quotient topology on \(H_\gamma \backslash {}^0G\).
`open scoped Langlands.RealReductive` supplies these measurable structures when
working with the measures directly.

For a measure \(\mu\) on `⁰G`, `OrbitalMeasureData μ γ` holds a measure
\(\mu_\gamma\) on \(H_\gamma\) with `IsHaarMeasure` and `IsMulRightInvariant`,
and a quotient measure \(\nu\). Its compatibility field uses
`Langlands.QuotientIntegration.IsCompatible` for these three measures.
That condition includes right translation invariance of \(\nu\) and the
Weil integral formula for compactly supported continuous functions.
The scale of \(\mu_\gamma\) is part of the supplied measure data.

`orbitalIntegralOn` calls `Langlands.TraceFormula.orbitalIntegral` with
the supplied \(\nu\) to integrate \(f(x^{-1}\gamma x)\) over the cosets
\(H_\gamma x\). Harish-Chandra, *Discrete series for semisimple Lie groups
II* (1966), Theorem 6 (p. 32) and Lemma 28 (p. 37), uses the
right-coset convention \(xG_\gamma\) with integrand \(f(x\gamma x^{-1})\).
Inversion interchanges the cosets and the integrands. The Library uses
the total Bochner integral for every \(\gamma \in {}^0G\) and every
function \(f : {}^0G \to \mathbb{C}\) with supplied measure data.
It has value zero outside the integrable domain. Harish-Chandra's
convergence result concerns semisimple \(\gamma\) and his test functions.
