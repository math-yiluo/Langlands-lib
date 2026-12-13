# Regular Cartan elements and the nilradical Lang map

Let \(H\) be the Cartan subgroup of a \(\theta\)-stable Cartan subalgebra \(\mathfrak h\), and let \(P\) be a parabolic pair whose split part is \(\mathfrak h\cap\mathfrak p\). If the root characters of a positive system take values different from \(1\) at \(h\in H\), then \(\operatorname{Ad}(h)-1\) is injective on the nilradical. The Jacobian of the nilradical Lang map at \(h^{-1}\) is therefore positive.

`mem_of_adjoint_eq_self_of_rootCharacter_ne_one` uses the adjoint eigenspace and Cartan root space results to put every \(\operatorname{Ad}(h)\)-fixed vector in \(\mathfrak h\). A fixed vector in the nilradical then commutes with the regular split direction of \(P\), since that direction also belongs to \(\mathfrak h\). Conjugation by negative powers of its exponential fixes the vector and tends to zero on the nilradical. Uniqueness of limits gives injectivity.

`nilradicalLangLinear_conj` expresses the differential at a Levi conjugate by conjugating its linear endomorphism. The determinant and its absolute value are unchanged under this conjugation, and conjugation by a linear equivalence preserves injectivity.

These are the infinitesimal facts used in the nilradical change of variables in Wallach, *Real Reductive Groups I* (1988), Lemma 7.4.9, printed p. 249. The Lean proof uses the root character condition and the contraction description of the nilradical.
