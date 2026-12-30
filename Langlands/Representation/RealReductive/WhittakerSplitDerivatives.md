# Transferring Whittaker derivatives on the split torus

`whittakerSplitDerivatives` proves `WhittakerSplitDerivatives`. Let $\mathcal D$ be the linear span of derivative words on the smooth vectors. Prepending or appending a letter preserves $\mathcal D$ by linearity.

## Reducing to nonpositive directions

The proof `derivatives_le` forms the smallest subspace $T$ of the smooth dual (algebraic dual of the smooth vectors) containing $\omega$ and closed under precomposition by derivatives of zero or negative restricted weight. All first derivatives of $\omega$ belong to $T$, by the root decomposition and the eigenfunctional equation in positive directions.

Inside $T$ consider those $L$ for which every first derivative belongs to $T$. This is a subspace containing $\omega$. For $X$ of nonpositive weight and arbitrary $Y$ the bracket relation gives
$$
 L d\pi(X)d\pi(Y) = L d\pi([X,Y])+ L d\pi(Y)d\pi(X).
$$
Both terms belong to $T$ for such $L$. Minimality now shows that every element of $T$ has all its derivatives in $T$. Thus $T$ contains every derivative word applied on the right of $\omega$.

## Absorbing the exponential factors

Put $A_H=\pi(\exp H)^{-1}$. For $X$ of weight $\alpha$, the adjoint action gives $d\pi(X)A_H=e^{\alpha(H)} A_H d\pi(X)$. Let `weights` consist of those $\beta$ for which each $D\in\mathcal D$ admits $E\in\mathcal D$ with
$$
 e^{\beta(H)}\omega A_H D=\omega A_H E
$$
for every $H$. These weights form an additive monoid by successive substitutions. For a simple root $\alpha$ choose a direction $X$ with $\omega d\pi(X)=z\omega$, $z\ne 0$. Taking $E=z^{-1}d\pi(X)D$ gives the weight $-\alpha$. Each negative root therefore belongs to this monoid by the expansion of positive roots into simple roots.

Finally, the functionals satisfying $L A_H=\omega A_H D$ for a single $D\in\mathcal D$ form a subspace containing $\omega$. Precomposing $L$ by a derivative of nonpositive weight first appends a letter to $D$ and introduces the exponential of that weight. The monoid property absorbs this exponential, giving the required stability. The first part of the proof now applies.
