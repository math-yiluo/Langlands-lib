# Prime factors of the split root product

`Langlands.Ngo.ToralRootPrimeStatement` states an auxiliary result for the
split discriminant in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§1.10, Lemma 1.10.1, printed p. 20. It isolates the possible coincidences of
root hyperplanes after passing from the integral character lattice to the field.

Let `P` be a reduced root datum with finitely many roots, full finite free
character and cocharacter lattices `X` and `Y`, and base `b`. Assume `k` is a
field satisfying `GoodCharacteristic k b` as in §1.1, p. 8. Write
$\ell_i$ for the image of $1\otimes\alpha_i$ in
$\operatorname{Sym}_k(k\otimes_{\mathbb Z} X)$. The proposition says that each
$\ell_i$ is prime and that $\ell_i$ divides $\ell_j$ precisely when $i=j$ or
$\alpha_i=-\alpha_j$ in the lattice. Thus a pair of opposite roots contributes
one prime factor twice in the product upstairs. Both universal assertions are
vacuous for an empty root system. This module states the proposition.
