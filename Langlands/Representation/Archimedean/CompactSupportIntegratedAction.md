# Integration of compactly supported weights

`integratedCompactSupportAction` associates a bounded operator to each continuous
compactly supported complex weight for a jointly continuous action on a complex
Hilbert space with a Borel measure \(\mu\) on the acting group that is finite
on compact sets. The map \(f \mapsto T_f\) is complex linear, with
\(T_f x = \int f(g) \cdot \pi(g)x \, d\mu(g)\). The uniform boundedness
principle gives a bound for the operator norms on the compact support, and the
Bochner integral inequality gives the operator bound in terms of the \(L^1\) norm.

For a second-countable topological group and an s-finite left-invariant measure,
let \(f,g,h\) be continuous compactly supported weights satisfying
\(h(x) = \int f(a)g(a^{-1}x)\,d\mu(a)\) at each \(x\).
The integrand in the two group variables vanishes off the product of the first
support and the product of the two supports. Fubini's theorem and left
invariance give \(T_h = T_f \circ T_g\).

A. W. Knapp, *Representation Theory of Semisimple Groups* (1986), §III.4,
printed p. 56, gives the vectorwise formula for smooth compactly supported
weights and left Haar measure. Its use in character theory is in §X.1,
printed pp. 333–334. The compact-support bound extends the formula to continuous
compactly supported weights and Borel measures finite on compact sets. The
convolution law follows by the Fubini argument above.
Source ID `knapp-1986-representation-theory-semisimple-groups`,
PDF SHA-256 `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
