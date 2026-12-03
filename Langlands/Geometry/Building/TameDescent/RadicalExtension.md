# Totally tamely ramified local fields from a root of a uniformizer

`tameRadicalLocalExtension` proves `TameRadicalLocalExtensionStatement` for a
nonarchimedean local field \(F\) of either characteristic and a natural number
\(e\) prime to its residue characteristic. It produces a finite intermediate
field \(L\) of the chosen separable closure, with the spectral local-field
structure. The extension has degree \(e\), its normalized order restricts to
\(e\) times the order on \(F\), and its inertia degree is one. A generator
\(\beta\) of \(L/F\) satisfies \(\beta^e=\varpi_F\) and has normalized order
one, where \(\varpi_F\) is the chosen uniformizer.

The proof uses the reduction map on the integers to see that \(e\) is nonzero
in \(F\). Then \(X^e-\varpi_F\) is separable and has a root in the separable
closure. The degree of its minimal polynomial gives \([L:F]\le e\).
Write \(d\) for the DVR ramification index and \(f\) for the inertia degree.
The local degree identity gives \(df=[L:F]\), so \(1\le d\le e\).
Evaluating the normalized order comparison on the uniformizer and using
\(\beta^e=\varpi_F\) gives \(e\operatorname{ord}_L(\beta)=d\). Since the
order of the nonzero root is an integer, it equals one. This forces \(d=e\),
\([L:F]=e\) and \(f=1\).

`exists_large_tame_odd_coprime` supplies odd such degrees beyond any prescribed
bound \(E\), also coprime to a fixed positive degree \(d\). It takes
\(1+2Epd\), where \(p\) is the residue characteristic.

## Source

Serre, *Local Fields* (1979), Chapter II §2, Proposition 3 and Corollaries
1–2, printed pp. 28–29, covers finite extensions of complete discretely valued
fields, the local degree identity and uniqueness of the valuation extension.
The registered source is `serre-1979-local-fields` with SHA-256
`109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`.
The radical construction is derived from these facts and the separability
and degree of \(X^e-\varpi_F\).
