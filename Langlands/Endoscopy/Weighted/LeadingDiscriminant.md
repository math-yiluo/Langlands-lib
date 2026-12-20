# Lie discriminants at a leading toral term

`LeadingDiscriminantStatement` isolates the root calculation used when replacing a regular toral element by its remainder in the centralizer of its leading term. It is derived from Waldspurger, *Endoscopie et changement de caractéristique* (preprint), §5.3, pp. 50–51, regularity and (1). For the weighted integral see also Waldspurger, *Endoscopie et changement de caractéristique – intégrales orbitales pondérées*, §6.1, pp. 1794–96 and §6.9, pp. 1805–06, the localization before (13).

## Toral data

Fix a based datum `D`, an absolute root set `R` indexed inside `D.I`, and a field with a rational grading `P`. Toral vectors evaluate additively on the full character lattice of `D`. In `LeadingPair`, the lift $Z_0$ has all evaluations of valuation at least $r\in\mathbb Q$ and their degree-$r$ reductions form the nonzero vector $Z$. Set
\[
 R'=\{i\in R: Z(\alpha_i)=0\}=\texttt{remainingRoots R Z}.
\]
The lift vanishes exactly on $R'$ among the roots in $R$. Every character evaluation of $X_0$ has valuation strictly greater than $r$, and each evaluation on a root in $R'$ is nonzero. The remainder $X_0$ may have a central component for $R'$.

The statement uses the grading of a tame frame `B` over a nonarchimedean local field $F$ with residue field identified by `A` with the finite field $k$. Thus the lifts are over the tame field, the reductions over $\bar k$, and the valuation extends the normalized additive valuation of $F$. The first conclusions are nonvanishing of all root evaluations of $Z_0+X_0$ on $R$ and valuation exactly $r$ on $R\setminus R'$. Indeed on $R'$ the evaluation is that of $X_0$. Elsewhere the leading reduction is nonzero, so the valuation of the lift is $r$ by the kernel condition for reduction and remains $r$ after addition of the deeper term.

## Ground-field discriminants

For an affine group scheme locally of finite type over $F$ and a rational Lie element, `InToralCoordinates` requires a split pinning after extension to the coordinate field, an identification `LeviCoordinates` of the character lattice, roots and coroot pairings, and a toral tangent with the specified character differentials whose image, after conjugation by a point over the coordinate field, equals the scalar extension of the given element. The statement takes this field to be the separable closure and uses `TameFrame.geometricPoint` to include the tame coordinates. Use this condition for $a$ in $\mathfrak g(F)$ with coordinates $Z_0+X_0$ and roots $R$, and for $b$ in $\mathfrak h(F)$ with coordinates $X_0$ and roots $R'$. The intended $H$ is the leading centralizer. The identity only needs those two coordinate descriptions and does not assert their existence or require an embedding of $H$ in $G$.

Write $q=\#k$, and $D_G(a)$ for the Lie discriminant over $F$. The last conclusion is
\[
 |D_G(a)|_F^{1/2}=q^{-r\,\#(R\setminus R')/2}|D_H(b)|_F^{1/2}.
\]
The left and right square-root factors are `lieDiscriminantFactor`. The reason for the exponent in `leadingMultiplier` is that both scalar extension and geometric conjugation preserve the discriminant, and in split toral coordinates its absolute value comes from the product over **all** absolute roots. The terms for $R'$ agree. The remaining valuations add to $r\,\#(R\setminus R')$, and the residue-normalized absolute value sends a uniformizer to $q^{-1}$. Thus the multiplier can be used separately over each field with the same residue cardinality and the same leading data, including when no root is lost.
