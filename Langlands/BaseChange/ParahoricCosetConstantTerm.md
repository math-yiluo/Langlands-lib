# Constant terms of functions invariant under conjugation by an open subgroup

`Langlands.BaseChange.ParahoricCosetConstantTerm` proves
`parahoricCosetConstantTerm : ParahoricCosetConstantTermStatement` (one universe `u`, the
universe of the field). It reduces the normalized constant term of a test function invariant
under conjugation by an open subgroup \(J\) to a finite sum of constant terms without the
average over \(K\). For a distribution on the Levi invariant under conjugation by \(L \cap K\),
the sum depends only on the double cosets \((K \cap P) \backslash K / J\). This is the first
step, formula (1), of Waldspurger's proof of his lemma IV 3 (i).

## Setting

- \(E\) is a nonarchimedean local field (`IsNonarchimedeanLocalField E`), \(G = GL_n(E)\) and
  \(K = GL_n(\mathfrak o_E)\) (`standardMaximalCompact E n`) with its Haar probability measure
  `standardCompactHaar E n`.
- \(B\) is a block shape of \(n\) (`GeneralLinear.BlockShape n`). \(P = LU\) is the standard
  upper block parabolic subgroup: \(L\) is the Levi `B.Levi E` (a product of the
  \(GL_{B_i}(E)\)), included in \(G\) block-diagonally by `B.leviEmbedding E`, and \(U\) is the
  unipotent radical `B.unipotentRadical E`. The Haar measure `standardRadicalHaar E B` on \(U\)
  gives \(U \cap K\) volume one, and \(\delta_P^{1/2}\) is
  `(LocalFieldData.ofInstances E).leviHalfModulus B`.
- `normalizedParabolicConstantTerm E B` is the Library's normalized constant term
  \[
  \varphi^P(\ell) = \delta_P(\ell)^{1/2} \int_U \int_K \varphi(k^{-1} \ell u k)\,dk\,du .
  \]
- `conj E a ψ` is the test function \(x \mapsto \psi(a^{-1} x a)\).
- `radicalConstantTerm E B ψ` is the constant term without the average over \(K\):
  \[
  c(\psi)(\ell) = \delta_P(\ell)^{1/2} \int_U \psi(\ell u)\,du .
  \]
  It is the composite of the Library's `radicalIntegral` and multiplication by
  \(\delta_P^{1/2}\) (`mulLocallyConstant`), so it is a linear map to Schwartz–Bruhat
  functions on \(L\).
- `Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph a) ψ` is
  \(x \mapsto \psi(a x a^{-1})\). A `Distribution (B.Levi E)` is a complex linear form on
  Schwartz–Bruhat functions on \(L\).

## Statement

Let \(J\) be an open subgroup of \(G\), write \(J_K = J \cap K\) (`J.subgroupOf K`), a
subgroup of finite index in \(K\), and let \(\varphi\) be a Schwartz–Bruhat function on \(G\)
with \(\varphi(j^{-1} x j) = \varphi(x)\) for all \(j \in J\) and \(x \in G\). The statement takes
a `Fintype` instance on \(K / J_K\) as an argument; `finite_quotient` shows that this quotient
is finite. `ParahoricCosetConstantTermStatement` says:

1. **Sum over \(K / J_K\).**
   \[
   \varphi^P = \operatorname{mes}(J_K) \sum_{k J_K \in K / J_K} c\bigl(x \mapsto \varphi(k^{-1} x k)\bigr),
   \]
   where \(k\) is the representative `Quotient.out` of the coset and \(\operatorname{mes}\) is
   the Haar probability on \(K\).
2. **Conjugation by \((L \cap K)(U \cap K)\).** For \(l \in L\) with \(l \in K\), \(v \in U \cap K\)
   and any test function \(\psi\),
   \[
   c\bigl(x \mapsto \psi((lv)^{-1} x\, l v)\bigr)(\ell) = c(\psi)(l^{-1} \ell\, l)
   \quad (\ell \in L).
   \]
3. **Invariant distributions.** Let \(D\) be a linear form on test functions on \(L\) with
   \(D(\psi \circ \operatorname{Ad} l) = D(\psi)\) for every \(l \in L \cap K\). Let \(r\) assign
   to each coset \(q \in K / J_K\) an element \(r(q) \in G\) such that its representative lies in
   \((L \cap K)(U \cap K)\, r(q)\, J\), that is,
   \(\mathrm{out}(q) = l v\, r(q)\, j\) with \(l \in L \cap K\), \(v \in U \cap K\), \(j \in J\). Then
   \[
   D(\varphi^P) = \operatorname{mes}(J_K) \sum_{q \in K / J_K}
   D\Bigl(c\bigl(x \mapsto \varphi(r(q)^{-1} x\, r(q))\bigr)\Bigr).
   \]

## Source

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), lemma IV 3 and the first part of its proof (printed
pp. 862–863). There \(\beta = \alpha^e\), \(f^{d,e}_\alpha\) (IV 1, printed p. 862) is the
characteristic function of \(\zeta^{nd/e} I_\beta\) divided by \(\operatorname{mes}(I_\beta)\),
and \(\zeta^{n/e}\) normalizes \(I_\beta\). The proof notes that \(f^{d,e}_\alpha\) is
bi-invariant under \(I_\beta\). In particular it is invariant under conjugation by
\(I_\beta\), which is the hypothesis on \(\varphi\) here with \(J = I_\beta\). The proof starts
from the decomposition of \(K\) as the disjoint union
\(K = \bigcup_{w \in W'} (K \cap U) K_L\, w I_\beta\), with \(K_L = L \cap K\) and \(W'\) the set of
elements \(w \in W\) of minimal length in their class \(W_L w W_{L(\beta)}\), and obtains
formula (1):
\[
(f^{d,e}_\alpha)^P = \sum_{w \in W'} \operatorname{mes}\bigl[(K \cap U) K_L w I_\beta\bigr]
\int_{K_L} \operatorname{Ad}(k) f_w\,dk,
\qquad f_w(\ell) = \delta_P(\ell)^{1/2} \int_U f^{d,e}_\alpha(w^{-1} \ell u w)\,du .
\]
Here the integral over \(K \cap U\) is absorbed into the integral over \(U\). Formula (1) is
an equality. The conclusion of lemma IV 3 (i) is a relation \(\sim_{K_L}\): by the definition
at the start of IV 3, the difference of the two sides is annihilated by every distribution
invariant under conjugation by \(K_L\).

The module proves this step for any open subgroup \(J\) and any function invariant under
conjugation by \(J\). It replaces the source's integral over \(K_L\) by part 3: it sums over
the cosets \(K / J_K\) instead of the double cosets and does not compute the volumes
\(\operatorname{mes}[(K \cap U) K_L w I_\beta]\). Grouping the cosets of part 3 by the
double coset of \(r(q)\) gives the source's coefficients. The module does not prove the
decomposition of \(K\) into double cosets; the representatives \(r\) are a hypothesis. The
Library's `parabolicParahoricRepresentative_bijective` describes the double cosets
\(P \backslash G / I_\beta\) by minimal permutation representatives. The source assumes that
\(E\) has characteristic zero; the module only uses that \(E\) is a nonarchimedean local field.

## Proof

**Averaging over \(K\)** (`integral_conj_eq_sum`). The function
\(k \mapsto \varphi(k^{-1} g k)\) on \(K\) is invariant under right translation by \(J_K\),
because \(\varphi\) is invariant under conjugation by \(J\). The Library's
`TwistedVanDijk.integral_eq_sum_quotient_out` turns its integral into
\(\operatorname{mes}(J_K) \sum_{q} \varphi(\mathrm{out}(q)^{-1} g\, \mathrm{out}(q))\).

**Part 1** (`normalizedParabolicConstantTerm_eq_sum`). Apply the averaging at
\(g = \ell u\) inside the integral over \(U\), pull the constant out and exchange the finite
sum with the integral over \(U\). Each summand is integrable by the Library's
`integrable_radical`.

**Invariance of the measure on \(U\).** Right translation by \(v \in U \cap K\) and conjugation
\(u \mapsto l u l^{-1}\) by \(l \in L \cap K\) (`B.leviAction E l`) carry Haar measures on \(U\) to
Haar measures. Both preserve \(U \cap K\). By the Library's `eq_standardRadicalHaar`, both
image measures are `standardRadicalHaar E B` (`integral_mul_right_radical`,
`integral_leviAction`).

**Part 2** (`radicalConstantTerm_conj`). First, \(\delta_P\) is a homomorphism to a commutative
group, so \(\delta_P(l^{-1} \ell l) = \delta_P(\ell)\). Put \(m = l^{-1} \ell l\) and
\(w = m^{-1} v^{-1} m \in U\). A computation in the group (`group`) gives
\[
(lv)^{-1}\, \ell u\, (lv) = m \cdot w \cdot (l^{-1} u l) \cdot v .
\]
Then the integral over \(u\) loses the conjugation by \(l^{-1}\), the right translation by
\(v\) and the left translation by \(w\) in turn. The first two use the invariance above, the last
the left invariance of Haar measure (`integral_mul_left_eq_self`). What remains is
\(\int_U \psi(m u)\,du\).

**Part 3** (`distribution_normalizedParabolicConstantTerm_eq_sum`). Apply \(D\) to part 1.
For each coset write \(\mathrm{out}(q) = l v\, r(q)\, j\). Since `conj E (a * b) = conj E a ∘ conj E b`
(`conj_mul`) and conjugation by \(j \in J\) fixes \(\varphi\), the summand is
\(c(\mathrm{conj}(lv)(\mathrm{conj}(r(q))\varphi))\). By part 2 it is
\(c(\mathrm{conj}(r(q))\varphi) \circ \operatorname{Ad}(l^{-1})\), and the invariance of \(D\)
under \(l^{-1} \in L \cap K\) removes the conjugation.
