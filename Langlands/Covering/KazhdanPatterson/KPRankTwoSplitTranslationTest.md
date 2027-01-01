# Translation of split correlations

`lineTrace_splitWordPeriod_of_span` reduces a line expansion for an entire
family of normalized periods to a condition at the empty word. Suppose the
tests on the ordinary determinant norm-one diagonal satisfy
`SplitTranslationAction` by right multiplication, the residue sizes are
positive, and the two shifts at each place have opposite nonzero degrees.
Let $\mu$ be a locally finite measure with a quotient measure compatible
with counting measure on the rational subgroup. The sufficient condition
is that the initial test belong to `splitCorrelationSpan`, the complex
linear span of
$$
 a\longmapsto\int f(az)\overline{g(z)}\,d\mu(z)
$$
for compactly supported continuous $f,g$ on the diagonal.

The construction comes from the three recurrences themselves.
`splitTranslationLetter` acts by $\sqrt{q_w}(R_{x_w}+R_{y_w})$ for the
trace, by $R_{x_w y_w}$ for the determinant and by $R_{(x_w y_w)^{-1}}$
for its inverse, where $R_a f(z)=f(za)$. The other letters act by the
identity. `splitTranslationWord` composes the operators with the first
letter on the outside. Positivity allows cancellation of the normalizing
factor. Induction on lists of the three letters then proves uniqueness
on every `tameLetters` list without assumptions on the other letters.

Commutativity allows the shifts to act on the first factor inside a
correlation. The second factor bounds the integration to a compact set,
justifying linearity of the integral. For one correlation, uniqueness
therefore gives the factorization required by `lineTrace_splitWordPeriod`.
Span induction extends this to arbitrary finite linear combinations using
linearity of the word operators, finiteness of the rational sums and the
subtraction and scaling rules for `LineTrace`.
