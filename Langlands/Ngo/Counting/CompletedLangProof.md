# Geometric Frobenius and integral Lang equations

`completedLang` proves [the completed Lang statement](CompletedLang.md),
the Lang step for the integral subgroup in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Lemma 8.2.4 and Proposition 8.2.5 (printed
pp. 143–144). Write \(E\) for the inertia fixed field and \(L=\widehat E\).

First compare the chosen arithmetic Frobenius of \(E\) with the restriction
of the inverse of a geometric lift. On the residue field of \(E\), the
chosen automorphism acts by the \(q\)-power map. This follows by lifting a
residue class to the integers and transporting the defining equality across
`fixedFieldIntegersEquiv`. The restriction has the same action by compatibility
of the absolute residue map with restriction. The residue homomorphism for
\(E\) is injective, so the two automorphisms agree. Restriction and completion
preserve inverses. This gives `completed_geometric` on \(L\).

Next `completedIntegers` identifies the adic completion of the integers of
\(E\) with \(\mathcal O_L\) over \(\mathcal O_F\), compatibly with the
arithmetic action. Thus applying geometric Frobenius after mapping the
arithmetic translate into \(L\) gives the original image. This is the
compatibility required by `IntegralModel.langTransport`. Apply it to
`langSurjective_integralPoints` for the given positive power to obtain
\(a\,\tau^n(b)=b\) in the integral subgroup.
