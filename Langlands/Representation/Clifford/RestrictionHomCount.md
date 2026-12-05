# Intertwiners of restrictions to a normal subgroup with abelian quotient

Let \(N\) be a normal subgroup of a group \(G\) containing every commutator, let \(Z\) be a subgroup
such that \(Z N\) has finite index, and let \(\rho\), \(\sigma\) be complex representations of \(G\)
on which \(Z\) acts by the same character \(\omega\). If \(\sigma\) is isomorphic to its twists by
all characters of \(G\) trivial on \(Z N\), then

\[
\mathrm{Hom}_N(\rho|_N,\sigma|_N)\;\cong\;\mathrm{Hom}_G(\rho,\sigma)^{[G:ZN]}
\]

as complex vector spaces (`nonempty_restriction_intertwiningMap_equiv`). This is the standard
computation of Clifford theory for a normal subgroup with finite abelian quotient: \(G\) acts on
\(\mathrm{Hom}_N(\rho|_N,\sigma|_N)\) by conjugation, the action factors through the finite abelian
group \(G/ZN\), and the eigenspace of a character \(\chi\) is \(\mathrm{Hom}_G(\rho,\sigma\otimes\chi^{-1})\).
Neither representation is assumed irreducible, admissible or finite-dimensional. In the Lean
statements \(Z N\) is written `Z ⊔ N`, and the twist \(\sigma\otimes\chi\) is `Langlands.twist χ σ`
(module `Langlands.Representation.Twist.Definitions`).

## Characters of a finite abelian group

- `sum_character_val`: for a character \(\psi\colon B\to\mathbb C^\times\) of a finite group,
  \(\sum_{b}\psi(b)\) is \(|B|\) if \(\psi=1\) and \(0\) otherwise (Mathlib's `sum_hom_units_eq_zero`).
- `card_characters_eq`, `finite_characters`: a finite abelian group \(A\) has exactly \(|A|\)
  characters with values in \(\mathbb C^\times\) (Mathlib's
  `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`; \(\mathbb C\) contains all roots of unity).
- `sum_characters_apply`: \(\sum_{\chi}\chi(a)\) is \(|A|\) if \(a=1\) and \(0\) otherwise. This is
  `sum_character_val` for the evaluation character \(\chi\mapsto\chi(a)\) of the character group,
  which is trivial exactly when \(a=1\) because characters separate the points of \(A\)
  (`CommGroup.forall_apply_eq_apply_iff`).

For a representation \(\pi\) of \(A\) on a complex vector space \(E\) of any dimension:

- `characterEigenspace π χ` is the subspace \(E_\chi=\{x : \pi(a)x=\chi(a)x\ \forall a\}\).
- `characterProjection π χ` is \(P_\chi=|A|^{-1}\sum_a\chi(a^{-1})\pi(a)\).
  `characterProjection_mem`: \(P_\chi\) takes values in \(E_\chi\) (reindex the sum by \(a\mapsto ba\)).
  `characterProjection_apply_of_mem`: on \(E_{\chi'}\), \(P_\chi\) is the identity if \(\chi'=\chi\) and
  zero otherwise (`sum_character_val` for \(\chi^{-1}\chi'\)).
  `sum_characterProjection`: \(\sum_\chi P_\chi=\mathrm{id}\) (`sum_characters_apply`).
- `characterDecomposition π`: the linear equivalence \(E\cong\prod_\chi E_\chi\),
  \(x\mapsto (P_\chi x)_\chi\), with inverse the sum of the components.

## Conjugation of intertwiners of restrictions

Let \(N\) be normal in \(G\), and let \(\rho\) on \(V\) and \(\sigma\) on \(W\) be complex representations
of \(G\).

- `restrictedConjugate N ρ σ g T` is \(\sigma(g)\circ T\circ\rho(g^{-1})\) for an \(N\)-intertwiner \(T\)
  of the restrictions; it is again an \(N\)-intertwiner because \(N\) is normal.
  `restrictedConjugation N ρ σ` is the resulting representation of \(G\) on
  \(\mathrm{Hom}_N(\rho|_N,\sigma|_N)\).
- `restrictedConjugation_of_mem`: elements of \(N\) act trivially.
  `restrictedConjugation_of_scalar`: elements of a subgroup \(Z\) acting on both representations by
  the same character \(\omega\) act trivially. `isTrivial_restrictedConjugation`: hence \(ZN\) acts
  trivially.
- `supQuotientCommGroup`: when every commutator lies in \(N\), the group structure of \(G/ZN\) is
  commutative (`CharacterSeparation.quotientCommGroup`).
- `eigenIntertwiningEquiv N ρ σ χ hχ`: for a character \(\chi\) of \(G\) trivial on \(N\), the
  \(N\)-intertwiners \(T\) with \(g\cdot T=\chi(g)T\) for all \(g\) are exactly the \(G\)-intertwiners
  \(\rho\to\sigma\otimes\chi^{-1}\); both have the same underlying linear map.
- `intertwiningMapCongrRight`: an equivalence \(\sigma\cong\sigma'\) gives a linear equivalence
  \(\mathrm{Hom}_G(\rho,\sigma)\cong\mathrm{Hom}_G(\rho,\sigma')\) by composition.

## The count

Assume moreover that \(ZN\) is normal of finite index, and that every commutator of \(G\) lies in
\(N\).

- `nonempty_equiv_twist_of_separating`: let \(\psi\colon Y\to\mathrm{Hom}(G,\mathbb C^\times)\) be a
  homomorphism from a group \(Y\) such that every \(\psi(y)\) is trivial on \(ZN\) and an element of
  \(G\) on which every \(\psi(y)\) is trivial lies in \(ZN\). If \(\sigma\cong\sigma\otimes\psi(y)\) for
  every \(y\), then \(\sigma\cong\sigma\otimes\chi\) for every character \(\chi\) trivial on \(ZN\),
  because every such \(\chi\) is some \(\psi(y)\) (`CharacterSeparation.exists_eq_of_separating`).
- `nonempty_restriction_intertwiningMap_equiv N ρ σ Z hcomm ω hω hω' htwist`: if \(Z\) acts on
  \(\rho\) and \(\sigma\) by the same character \(\omega\) and \(\sigma\cong\sigma\otimes\chi\) for every
  character \(\chi\) trivial on \(ZN\), there is a linear equivalence between
  \(\mathrm{Hom}_N(\rho|_N,\sigma|_N)\) and the functions from `Fin (Z ⊔ N).index` to
  \(\mathrm{Hom}_G(\rho,\sigma)\). The conjugation action descends to the finite abelian group
  \(A=G/ZN\) (`Representation.ofQuotient`), and `characterDecomposition` splits the space into the
  eigenspaces of the characters of \(A\). The eigenspace of a character, lifted to \(G\), is
  \(\mathrm{Hom}_G(\rho,\sigma\otimes\chi^{-1})\) by `eigenIntertwiningEquiv`, which is isomorphic to
  \(\mathrm{Hom}_G(\rho,\sigma)\) by the twist hypothesis and `intertwiningMapCongrRight`. Finally
  \(A\) has \([G:ZN]\) characters (`card_characters_eq`).
- `finrank_restriction_intertwiningMap`: when \(\mathrm{Hom}_G(\rho,\sigma)\) is finite-dimensional,
  \(\dim\mathrm{Hom}_N(\rho|_N,\sigma|_N)=[G:ZN]\cdot\dim\mathrm{Hom}_G(\rho,\sigma)\).
