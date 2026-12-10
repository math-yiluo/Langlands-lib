# Regrouping regular count and geometric terms

Group the regular rational lifts and regular count triples by their rational
stable class and ordinary conjugacy class away from \(p\). An away class with
mismatched stable components has neither adelic classes nor count triples. At a
nonelliptic real stable class, the real vanishing forces each geometric term to
be zero and the real ellipticity criterion excludes count triples. On a matching
elliptic fibre, `regularEllipticFibreComparison` gives a shared weight and a
finite family of nonnegative real twisted orbital integrals.

`regularFibreSumsComparison` starts from the finite support of the geometric
terms over the lifts. Regrouping preserves their sum and finite support. The
weighted-fibre sum lemma then gives finite support on the count side and
identifies the total count sum with the geometric sum. The proof uses the
compatibility of algebraic and spectral real ellipticity, the local inner-form
models at the reference elements, and the invariance of the relative Hasse
multiplicity as separate hypotheses. This implements the regrouping of the
regular terms in Kottwitz, J. Amer. Math. Soc. **5** (1992), §§19.2–19.5, and
Invent. Math. **108** (1992), formulas (5.1)–(5.2).
