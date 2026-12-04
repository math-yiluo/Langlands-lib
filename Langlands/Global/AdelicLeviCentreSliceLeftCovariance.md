# Left covariance of the Levi centre action on full adelic slices

The module `Langlands.Global.AdelicLeviCentreSliceLeftCovariance` works over a number
field \(F\) with an affine group scheme \(M\) over \(F\), smooth of relative dimension \(d\),
with the commutator calculus hypothesis `AdelicDifferentialCommutator` for \(M\), a group
\(A\), and a homomorphism \(j : M(\mathbb A) \to A\). Let \(z\) be an element of the centre
of the complexified enveloping algebra of \(M(F_\infty)\) (`AdelicEnvelopingCenter`), and let
\(f, df : A \to \mathbb C\). The hypothesis `HasLeviCentreLeftAction` for the restriction
\(j_\infty\) of \(j\) to \(M(F_\infty)\) says that for every \(x \in A\) the slice
\(m \mapsto f(j_\infty(m)x)\) is plot-smooth on \(M(F_\infty)\) and \(df(x)\) is the value at
\(1\) of \(z\) applied to that slice.

## Statement

`HasLeviCentreLeftAction.levi_mul`. Assume `HasLeviCentreLeftAction` for \(j_\infty\),
\(z\), \(f\), \(df\), and that \(M\) is connected reductive. Let \(a \in M(\mathbb A)\) and
\(c \in \mathbb C\) with \(f(j(a)x) = c\,f(x)\) for all \(x \in A\). Then
\(df(j(a)x) = c\,df(x)\) for all \(x \in A\).

With \(c = 1\) this says that left invariance of \(f\) under a point of \(M(\mathbb A)\), in
particular under the rational points \(M(F)\), passes to \(df\).

## Proof

Write \(a = a_\infty b\) with \(a_\infty \in M(F_\infty)\) and \(b \in M(\mathbb A_f)\)
(`pair_projections`); the two factors commute (`factors_commute`). Put
\(x_b = j(b)x\). For \(u \in M(F_\infty)\),
\(j_\infty(a_\infty u)\,x_b = j(a)\,(j_\infty(u)x)\), so the left translate by \(a_\infty\)
of the slice of \(f\) at \(x_b\) is \(c\) times the slice of \(f\) at \(x\).

On a fixed slice the left-increment formula agrees with the right action of \(z\)
(`HasLeviCentreLeftAction.slice`, which uses that \(M\) is connected reductive); this gives
\(df(j(a)x) = df(j_\infty(a_\infty)x_b)\) as the value at \(a_\infty\) of \(z\) applied to the
slice at \(x_b\). Right enveloping differentiation commutes with left translation
(`plotSmoothEnvelopingAction_leftTranslation`), so this value is the value at \(1\) of
\(z\) applied to the left translate, which is \(c\) times the value at \(1\) of \(z\) applied
to the slice at \(x\), that is \(c\,df(x)\).

## Provenance

This is the elementary fact, used without comment whenever the centre of the
enveloping algebra of \(M_Q(F_\infty)\) acts on automorphic forms on
\(U_Q(\mathbb A)M_Q(F)\backslash G(\mathbb A)\), that \(z\varphi\) keeps the left invariance
of \(\varphi\) under \(M_Q(F)\): left translations commute with derivatives along right
increments.
