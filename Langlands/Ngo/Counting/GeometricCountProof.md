# Geometric translation count

`Langlands.Ngo.Counting.geometricCount` proves `GeometricCountStatement`,
the geometric twist used in the counting formula of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Proposition 8.1.6. The proof reduces
the count to `compactModelCount` by realizing several equivariant copies
of the same geometric endomorphism inside one model over the ground field.

Let $k$ be a finite field of order $Q$, $K=\bar k$ and $\ell$ a prime
different from the characteristic. Let a finite type commutative group
scheme $G$ act on a separated finite type scheme $X$ over $k$. For
$p\in G(K)$ write $T_p$ for translation, $\sigma$ for geometric Frobenius
on points, and $\Phi$ for the base change of the $Q$-power Frobenius of
$X$. Set $f=\Phi\circ T_{p^{-1}}$. By `TranslationModel.twistEquiv` the
solutions of $p\cdot\sigma x=x$ correspond to the fixed $K$-points of $f$.
Indeed $\Phi(\bar y)=\bar x$ means $y=\sigma x$ under the base change
identification. This determines the inverse in the translation operator.

## A finite-order model

`rationalize` gives a finite extension $E/k$, an embedding $b:E\to K$ and
$q\in G(E)$ extending to $p^{-1}$ under $b$. Write $P=\operatorname{Spec} E$
and $Y=X\times_k P$. The projection $Y\to X$ is finite, so $Y$ satisfies
the required separation and finite type hypotheses. The automorphism
$e(x,t)=(q(t)\cdot x,F_P^{-1}(t))$ of `TranslationModel` has finite order
by `shift_periodic`, using finiteness of $G(E)$ and $P(E)$.

`count_translation` applies `TranslationCopies` with $U=\operatorname{Spec} K$.
The index set $I=P(K)$ is finite and contains $b$. The copy at $b$ is
equivariant for $f$ and $g=(F_Y\circ e)_K$. Transport by inverse powers
of $e$ gives equivariant open and closed immersions $j_t:X_K\to Y_K$ for
every $t\in I$. They induce a bijection $I\times X_K(K)\simeq Y_K(K)$.
By `disjoint_cover_of_bijective` their images are disjoint and cover $Y_K$.

## Cancelling the number of copies

`count_model` uses `frobeniusFixedPointsEquiv` in degree one to identify
the model solutions with $\operatorname{Fix}(g)$. Finite order gives
finiteness by `finite_frobeniusFixedPoints_of_pow_eq_refl`, and
`compactModelCount` identifies their number with `compactTrace` of $g$.
In `count_copies`, equivariance restricts the point bijection to
$I\times\operatorname{Fix}(f)\simeq\operatorname{Fix}(g)$. This implies
finiteness of $\operatorname{Fix}(f)$ by choosing one index. Together with
`compactTrace_copies` it gives
$$
 |I|\operatorname{compactTrace}_\ell(f)
 = \operatorname{compactTrace}_\ell(g)
 = |I|\,|\operatorname{Fix}(f)|.
$$
The positive integer $|I|$ is nonzero in `PadicAlgCl ℓ`, so it cancels.
Finally, `geometricCompact` computes pullback by the composite $f$ in
each degree as $T_{p^{-1}}^*\Phi^*$. Substitution in the alternating sum
of traces gives exactly the product of `compactTranslation` and
`compactFrobenius` in the statement.
