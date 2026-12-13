# Frobenius minimal polynomial under restriction of scalars

`Langlands.AbelianVariety.WeilRestrictionFrobeniusStatement` quantifies over
finite fields \(k,K\) in `Type` with a \(k\)-algebra structure on \(K\), and
an arbitrary abelian variety \(B/K\). It asserts the existence of an abelian
variety \(A/k\) with
\[
 m_A(T)=m_B(T^{[K:k]}),
 \qquad m_C=\operatorname{minpoly}_{\mathbb Q}(\mathrm{Frob}_C).
\]
Here `frobenius0` is the image in the rational endomorphism algebra of the
scheme Frobenius for the cardinality of the ground field of each variety.
Both varieties are group objects over spectra with `IsAbelianVariety`.
The conclusion records just the polynomial property of the witness. There is
no positive dimension assumption. In the zero endomorphism ring the minimal
polynomial is one.

## Origin

J. Tate, *Classes d’isogénie des variétés abéliennes sur un corps fini*,
Séminaire Bourbaki, Exposé 352, §3, proof of Lemma 1, printed p. 100
(PDF p. 7), equation (5), `tate-1968-classes-isogenie-bourbaki-352`,
SHA-256 `a23d9cd18c2ccc155285428ca02f284bc546711c9eb9fe43555dd020fdd328f3`.
Tate takes a simple variety over the larger field and gives the substitution
for characteristic polynomials, explaining it by induction of Tate modules.
The statement here is a derived minimal polynomial version. In the split
Weil restriction Frobenius cycles the factors and its \([K:k]\)-th power
acts by the larger field Frobenius on the identity factor. Separating the
powers into residue classes modulo \([K:k]\) therefore tests annihilation one
class at a time, independently of simplicity.
