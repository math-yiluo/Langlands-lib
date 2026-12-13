# The weighted character formula as a Weyl sum

Let $P$ be the positive system in the periodic factor $\varphi$ and let
$Q$ be the positive system of a regular parameter $\lambda$. Assume that
$\chi$ is a continuous character with differential $\lambda-\rho_P$.
Write $O_f(t)$ for the full integral of $f(x^{-1}tx)$ on ${}^0G$, and
assume that on regular $t=\exp X$ we have
$\varphi(t)=D_P(X)O_f(t)$ with $D_P$ from `CuspidalWeylProducts`.

`CuspidalWeyl.formula` proves that $\lambda$ is a Harish-Chandra
parameter and constructs a function $\Theta$ satisfying the character
formula. With $q=(\dim\mathfrak p-\dim\mathfrak a_G)/2$, it gives on
the regular Cartan
$$
 |\operatorname{disc}(t)|\Theta(t)O_f(t)=
 (-1)^q(-1)^{|P\setminus Q|}\sum_{w\in W}
 (\varphi\chi)(w^{-1}\cdot t).
$$
The identification of the full group with ${}^0G$ is `fullSliceEquiv`.

The proof transfers analytic integrality to $\lambda-\rho_Q$.
Dominance follows from the definition of $Q$. Use the characters and
determinants of `CuspidalWeylNumerator` and take the characters of the
negative root lines for the denominator. This denominator equals
$D_Q(-X)$, nonzero at regular points by the discriminant product.
On the compact Cartan define $\Theta$ by division and put it equal to
zero off the Cartan. This supplies all fields of the character formula.

Multiplication by the absolute discriminant leaves $D_Q(X)$ times the
signed numerator. Left translation in the full Haar integral gives
$O_f(a^{-1}ta)=O_f(t)$. Conjugation preserves regularity, so `summed`
can apply the periodic-factor identity to every conjugate and use `term`
for each summand. Finiteness of the compact Weyl group permits ordinary
finite sums throughout.

The formula combines the character convention of Knapp (1986), Theorem
12.7, p. 436 with the elliptic Fourier pairing of Wallach, *Real Reductive
Groups I* (1988), §8.7.3, p. 325. Only the values of the function on the
regular compact Cartan are prescribed by this character formula.
