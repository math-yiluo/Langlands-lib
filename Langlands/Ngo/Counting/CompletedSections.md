# Identification of Galois and completed Frobenius fixed sections

Let $F$ be a nonarchimedean local field, $K/F$ a Galois extension, $L$ the completion of the maximal unramified extension and $Z$ an $F$-scheme. Choose a lift of geometric Frobenius to the absolute Galois group of $F$ and write $\tau$ for its action on $L$.

`Langlands.Ngo.Counting.CompletedSectionsStatement` says that extension gives a bijection of $Z(F)$ with the Galois fixed sections over $K$. There is a unique equivalence
$$Z(K)^{\mathrm{Gal}(K/F)}\simeq Z(L)^{\tau}$$
which takes the extension of each rational section to its extension over $L$ and respects rational actions. Explicitly, for any group scheme acting on $Z$ and any $g\in G(F)$, the equality $gp=q$ holds over $K$ exactly when it holds for the corresponding sections over $L$. Both appearances of $g$ use the coefficient equivalence from points of the base change.

This internal comparison supplies the rational sections needed on both sides of the local counting argument in Ngô §§8.2.4–5. It allows the field used to define the Galois action to be chosen separately from the separable closure used to construct $L$.
