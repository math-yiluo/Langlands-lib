# Algebraization of vector bundles by projective modification

Let \(f:Y\to X\) be a morphism of complex schemes. Suppose that the algebraic
structure sheaf of \(X\) maps isomorphically to \(f_*\mathcal O_Y\) and that
degree-zero analytification comparison holds for \(\mathcal O_Y\). Analytification
preserves the structure sheaf, so these two isomorphisms identify
\(f^{\mathrm{an}}_*\mathcal O_{Y^{\mathrm{an}}}\) as a module with
\(\mathcal O_{X^{\mathrm{an}}}\). On each open, the scalar map to an algebra
whose underlying module is free of rank one is bijective. Thus
`complexHolomorphicUnitIso` bundles the scalar comparison map itself as an
isomorphism.

For a finite locally free analytic module \(M\), suppose that its inverse image
on \(Y^{\mathrm{an}}\) comes from an algebraic module \(F\) on \(Y\).
`complexModuleDirectImageAlgebraizationIso` requires both the degree-zero
comparison \((f_*F)^{\mathrm{an}}\to f^{\mathrm{an}}_*(F^{\mathrm{an}})\)
and the canonical analytic scalar map
\(\mathcal O_{X^{\mathrm{an}}}\to f^{\mathrm{an}}_*\mathcal O_{Y^{\mathrm{an}}}\)
to be isomorphisms. The scalar isomorphism makes the adjunction unit on \(M\)
invertible. The construction composes the comparison at \(F\), the direct
image of the given algebraization, and the inverse of that unit to exhibit
\(f_*F\) as an algebraic model of \(M\).

The reduction `properAnalyticLocallyFreeQuotient_of_projective` assumes
projective algebraization of finite locally free analytic modules, degree-zero
projective comparison for coherent modules, and descent of finite local
freeness along analytification. It also assumes that each smooth proper
complex scheme \(X\) admits an \(H\)-projective morphism \(f\colon Y\to X\)
with \(Y\) reduced and \(H\)-projective over \(\mathbb C\), and with
\(\mathcal O_X\to f_*\mathcal O_Y\) an isomorphism. It applies projective
algebraization on \(Y\) and comparison to \(\mathcal O_Y\) and \(F\).
Proper direct image preserves coherence and hence finite presentation on the
target. The descent of finite local freeness along analytification makes the
model a vector bundle. The isomorphism to \(M\) supplies the required epimorphism.

This specializes the direct-image step of SGA 1, Exposé XII, Théorème 4.4,
proof part 2 (printed p. 250, PDF p. 266), to finite locally free modules
under the scalar isomorphism hypothesis. The comparison is the degree-zero
case of Théorème 4.2 (printed p. 248, PDF p. 264).
