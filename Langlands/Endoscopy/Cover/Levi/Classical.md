# Classical embeddings and the covered triangle

`Langlands.Endoscopy.Cover.LeviClassicalStatement` compares the Weil forms
in Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. **148** (2026), (6.2.1) on p. 1280, Corollary 6.2.2 and
Proposition 6.3.1 on pp. 1281–1282, and Lemma 6.4.3 and Fact 6.4.4 on
pp. 1283–1284. It isolates the group calculation after the covered triangle
and the comparison of cochains have been supplied.

Write `D` and `H` for the dual Levi and ambient groups, `E` and `G` for
their ordinary extensions of `W`. The extension on `E` has splitting `s`.
Given a covered embedding `η` specified by `j` and `n`, choose an isomorphism
`τ` to the central twist with underlying value `S.inl (r w) * x` on an
element `x` over `w`. In the application `r` is the image of the cochain for
$R(M_{\mathrm{ab}},G)$ in the connected centre, as in `LeviWeilTwistStatement`.
Then `ξ = η ∘ τ` is an injective continuous homomorphism over `W`, inducing
`j` on the kernel. It sends $d s(w)$ to $j(d r(w)) n(w)$, suppressing the
kernel inclusions. The order follows by applying `τ` separately to the two
factors. In particular the ordinary embedding depends on the chosen twist.

For the comparison, `u` is the internal torus cocycle and `v` the full one.
Assume `U` restricts to `i` on the dual torus, `α` has the coordinates of
`U` as in `IsTorusLeviEmbedding`, and `η ∘ α = V`. Use the parameter twists
`e` and `f` with cochains $a(w)=\phi(w)_{\rm left}$ and
$b(w)=\psi(w)_{\rm left}$ for the internal and full torus respectively.
The cochain hypothesis is

$$r(w)i(a(w))=i\bigl(z b(w) ({}^w z)^{-1}\bigr).$$

Here the action factors through `q`. In Proposition 6.3.1 the product over
orbits splits off the internal contribution, and the comparison for inflated
χ-data gives the remaining coboundary. The second cochain in the sentence
on p. 1282 referring to $R(S,M)$ is read as $r_{S,M}$, as in the preceding
formulas and the subsequent subproduct calculation. The hypothesis allows
arbitrary topological input groups and makes the coboundary explicit.

The two maps `τ ∘ U ∘ e` and `α ∘ f` are related by conjugation by `i z` in
the covered Levi. Indeed on the ordinary point $(x,w)$ conjugation replaces
$x$ by $z x ({}^w z)^{-1}$. Applying `η` gives the corresponding comparison
of `ξ ∘ U ∘ e` with `V ∘ f` by $j(i(z))$. Thus `z = 1` gives literal equality.
If the representatives of `ξ`, `U ∘ e`, `V ∘ f` are further conjugated by
$g,m,h$ respectively, the conjugator from the new direct embedding to the
new composite is $g j(m) j(i(z)) h^{-1}$ in the ambient dual group.
