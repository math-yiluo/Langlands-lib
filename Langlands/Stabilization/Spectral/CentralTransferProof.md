# Proof of central character compatibility

The module proves `CentralTransferStatement` of `CentralTransfer` as the
theorem `centralTransfer`. For the matching rows recorded by `CentralRow` the
calculation is the one suggested by Mœglin–Waldspurger, vol. II, X.5.4,
pp. 1208–1209.

`CentralRow.translate` proves $T(Lx)=\lambda^{-1}R(Tx)$ in the stable
quotient for one central pair. By `Matching.Determines.eq_of_eval_eq` it
suffices to compare the two classes at every regular stable evaluation.
Write each evaluation index as the translate of an index $j$, using that the
shift is a bijection. `Matching.IsTransfer.eval_apply` writes the left side as
the translated row applied to $Lx$. The row with translated representatives
computes it, and the translated ambient test cancels the displacement of
each evaluation point. The factor law leaves the same scalar $\lambda^{-1}$
in every term. The remaining sum is the evaluation of $Tx$ at $j$, which is
the value of $R(Tx)$ at the translated index.

`centralPair_character` considers the projection of the fiber product to
$Z$. It is onto because the auxiliary map $p$ is onto: a point $z$ lifts to
the pair $(y,z)$ with $p(y)=r(z)$. The ratio $\lambda^{-1}\chi$ on the fiber
product is trivial on the kernel of the projection by the hypothesis relating
$\chi$ and $\lambda$. It descends through the quotient by the kernel, and the
isomorphism of this quotient with $Z$ gives $\mu$. Uniqueness follows because
every point of $Z$ lifts to a pair.

`stable_sum_iff` fixes a test $f$ with zero stable orbital integrals. Its
central translates $R(z)f$ also have this property. If the sum is stable, its
value on each translate gives the identity
$\sum_i \pi_i(f)\chi_i(z)=0$ of functions of $z$ on the auxiliary center.
The characters $\chi_i$ are distinct, and stay distinct as maps to the
multiplicative monoid of $\mathbb C$. Dedekind independence
(`linearIndependent_monoidHom` of Mathlib) forces every coefficient
$\pi_i(f)$ to vanish. The reverse direction adds the vanishing identities.

`centralTransfer` combines these. Its second component is `stable_sum_iff`.
For the first, `centralPair_character` gives the unique character $\mu$ with
the stated values on central pairs. To check the action on $\pi\circ T$ at a
point $z$ of $Z$, lift $z$ to a central pair $(z_1,z)$. Applying $\pi$ to the
identity of `CentralRow.translate` and using the character of $\pi$ under
$R(z_1)$ gives $\pi(T(L(z)x))=\lambda(z_1,z)^{-1}\chi(z_1)\,\pi(Tx)
=\mu(z)\,\pi(Tx)$.
