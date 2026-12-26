# Regrouping the scalar correction by character lattice

`coordinateExpansion` proves `CoordinateExpansionStatement` in its full
universe generality (`CoordinateExpansionStatement.{u, v}`, with `F` in
universe `u` and the Euclidean space in universe `v`). The argument
connects the signed inverse term of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.3.2(3), printed p. 281, to the
lattice indexing of II.3.2(5), p. 282, using the lattice classes of
II.3.1, p. 276.

## Normalization

The correction family is `correctionFamily` with coefficient vectors
$q(\alpha)\alpha$ and bases
$b_\alpha=|\chi_\alpha(t)-\chi_\alpha(t)^{-1}|_F$ (`perturbationBase`),
evaluated at half the spectral parameter as in II.1.5, p. 194. The set
$T$ contains every nonzero restricted root, with both signs, and
$n=\dim a-\dim\mathfrak a_{\tilde G}$. The weight of a subset is
$b(B)=2^{-n}\,\mathrm{basisWeight}(B)$ for the vectors
$\rho_\beta=q(X_\beta)X_\beta$. The factor $2^{-n}$ is the product of
the halves of the $n$ logarithms; it stays because the sum runs over
both signs of each root. The rank sign $(-1)^n$ of the inverse in (3) is
kept on both sides: on the left as the factor $(-1)^n$, on the right
inside `inverseClassSum`. The display (5) has no rank sign. Real
logarithms are Lean's totalized `Real.log` throughout.

## The implemented proof

1. **Regrouping.** `sum_classSum` writes the full basis sum
   `basisSum F S n b` as the sum of the `classSum` over
   `classes S n`. Distributing $(-1)^n$ over this sum turns the right
   side into $(-1)^n\,$`basisSum F S n b t`, so it remains to prove
   that the regular value equals `basisSum F S n b t`.

2. **Volume expansion.** `rootExpansion`, applied with the bases
   `perturbationBase a F χ t`, writes the regular value as the sum over
   the $n$-element subsets $A\subseteq T$ of the Gram volume of $A$
   times $\prod_{\alpha\in A}q(\alpha)\log(b_\alpha)/2$.

3. **Change of index.** By hypothesis $X(\chi(\alpha))=\alpha$ for
   $\alpha\in T$, with $X_\beta=e(\beta)$ the image of the real
   coordinate vector of $\beta$. Hence $A\mapsto\chi(A)$ and
   $B\mapsto X(B)$ are mutually inverse bijections between the
   $n$-element subsets of $T$ and those of $S=\chi(T)$ (the private
   lemma `reindex`). They preserve the Gram volume (`vol_image`), and
   $\chi$ is injective on $T$.

4. **Weights.** For $B\subseteq S$, write $x_\beta=X_\beta$ and
   $q_\beta=q(x_\beta)$. The Gram matrix of the $q_\beta x_\beta$ is
   that of the $x_\beta$ multiplied on both sides by the diagonal matrix
   of the $q_\beta$, so the volume is multiplied by
   $|\prod_{\beta\in B}q_\beta|$ (`scale`). Since $x_\beta\neq0$
   (the roots in $T$ are nonzero),
   $|q_\beta|\operatorname{sign}\langle x_\beta,q_\beta x_\beta\rangle=q_\beta$,
   also when $q_\beta=0$ (`sign`). Therefore `basisWeight` equals the
   Gram volume of the $x_\beta$ times $\prod_\beta q_\beta$
   (`weight_eq`). The logarithms of `basisProduct` are those of the
   `perturbationBase` values, and the $n$ halves give $2^{-n}$. Each term
   of step 2 thus equals $b(\chi(A))\,$`basisProduct F (χ A) t`
   (`transport`).

5. **Dependent subsets.** If the Gram volume of the $x_\beta$,
   $\beta\in B$, is nonzero, these vectors are linearly independent, so
   the real coordinate vectors of the $\beta$ are independent and $B$ is
   in `rootBases S n` (`basis_of_nonzero`). On the other subsets the
   weight vanishes by step 4, so the sum over all $n$-element subsets of
   $S$ equals `basisSum F S n b t` (`drop_dependent`).

Combining steps 2–5 gives the regular value as `basisSum F S n b t`,
and step 1 finishes the proof.
