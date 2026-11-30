# Extensions of a representation of a normal subgroup differ by characters

This module shows two things, assuming that every self-intertwiner of
the restriction to a subgroup \(N\) is scalar. On a nonzero space, two
extensions of a representation of a normal subgroup \(N\) to a larger
group \(H\) differ by a character of \(H\) trivial on \(N\). And for a
nontrivial such character, the twist admits no nonzero intertwining
map to the original representation, on any space. On a nonzero space
the twist is therefore inequivalent to the original representation.
These are parts (iii) and (ii) of Mezo's Lemma 4.1, which describe how
the intermediate extension constructed in Step 3, to a fixed subgroup
containing \(\widetilde Z\widetilde M^{n}\), varies with its choice.
Mezo's Lemma 4.2 then shows that the representations induced from two
such extensions to the same subgroup are equivalent. That lemma is not
treated here. The module is generic: it makes no reference to covering
groups.

The Library's module `Langlands.Representation.Clifford.Twist` proves
the corresponding statements for finite-dimensional representations
whose restriction to \(N\) is irreducible (`Clifford.exists_twist_equiv`
under the hypothesis that all commutators lie in \(N\), and
`Clifford.eq_of_twist_equiv`), where Schur's lemma holds automatically.
Mezo's representations are in general infinite-dimensional, so this
module assumes the scalar property directly. The twist is the Library's
`Langlands.twist`, in which \(h\) acts by \(\chi(h)\pi(h)\).

## Setting

\(H\) is a group, \(N\) a subgroup, \(V\) a complex vector space and
\(\pi\) a representation of \(H\) on \(V\).
`HasScalarRestrictionEndomorphisms N π` states that every intertwining
map from the restriction of \(\pi\) to \(N\) to itself is a scalar
multiple of the identity. For an admissible irreducible restriction to
\(N\) of a representation of a topological group, the Library's
`admissibleSchur_scalarEndomorphism` gives this property.

## Extensions differ by characters

`exists_twist_eq_of_comp_subtype_eq`: let \(N\) be normal and \(V\)
nonzero, and let \(\pi'\) be a second representation of \(H\) on \(V\)
with the same restriction to \(N\) as \(\pi\). If \(\pi\) has the scalar
property, there is a character \(\chi\colon H\to\mathbb C^\times\)
trivial on \(N\) with \(\pi'=\chi\pi\).

The proof is the following. For \(h\in H\) the operator
\(\pi'(h)\pi(h)^{-1}\) commutes with \(\pi(x)\) for \(x\in N\): since
\(h^{-1}xh\in N\), the two representations agree on it, and
\(\pi'(h)\pi(h^{-1}xh)\pi(h)^{-1}=\pi'(xh)\pi(h)^{-1}=\pi(x)\pi'(h)\pi(h)^{-1}\).
Hence \(\pi'(h)=c(h)\pi(h)\) for a scalar \(c(h)\), which is nonzero
because \(\pi'(h)\) is injective on the nonzero space \(V\). Comparing
\(\pi'(gh)\) with \(\pi'(g)\pi'(h)\) shows that \(c\) is multiplicative,
and \(c=1\) on \(N\). Conversely, a twist of \(\pi\) by a character
trivial on \(N\) has the same restriction to \(N\); this is the
Library's `Clifford.twist_comp_subtype`.

## Twisting changes the class

- `eq_of_twist_intertwiningMap`: for characters \(\chi\), \(\chi'\)
  trivial on \(N\), if \(\pi\) has the scalar property and there is a
  nonzero intertwining map from \(\chi\pi\) to \(\chi'\pi\), then
  \(\chi=\chi'\). The map intertwines the restriction of \(\pi\) to
  \(N\) with itself, so it is a nonzero scalar \(c\), and the identity
  \(c\chi(h)\pi(h)v=\chi'(h)c\pi(h)v\) at a vector \(v\) with
  \(\pi(h)v\neq0\) gives \(\chi(h)=\chi'(h)\).
- `twist_intertwiningMap_eq_zero`: by the same argument, for a
  nontrivial character \(\chi\) trivial on \(N\), every intertwining map
  from \(\chi\pi\) to \(\pi\) is zero. An equivalence between
  nonzero representations is a nonzero intertwining map, so this is the
  form, for intertwining maps, of the inequivalence in Mezo's part (ii).

## Sources

Mezo, *Metaplectic tensor products for irreducible representations*,
Pacific J. Math. 215 (2004), 85–96,
[doi:10.2140/pjm.2004.215.85](https://doi.org/10.2140/pjm.2004.215.85),
§4, Lemma 4.1, printed pp. 91–92 (PDF pp. 8–9), paraphrased there
from a preprint of H. Sun. The lemma follows the remark, after Step 3,
that the extension to a fixed subgroup depends on choices. Lemma 4.2,
printed p. 92, states that the representations of the covered Levi
subgroup induced from two extensions of \(\rho'\) to the same subgroup
are equivalent. For a subgroup
\(\widetilde H\supseteq\widetilde Z\widetilde M^{n}\) of the covered
Levi subgroup and an extension \(\pi\) of \(\rho'\) to \(\widetilde H\),
with \(\chi\) running over the characters of \(\widetilde H\) trivial on
\(\widetilde Z\widetilde M^{n}\), part (ii) states that \(\chi\pi\) is
inequivalent to \(\pi\) unless \(\chi\) is trivial, and part (iii) that
every extension of \(\rho'\) to \(\widetilde H\) has the form
\(\chi\pi\). Mezo proves (ii) with Schur's lemma, as here. He proves
(iii) from part (i), the decomposition of the representation induced
from \(\rho'\) into the representations \(\chi\pi\), by Frobenius
reciprocity and Mackey's decomposition. The module proves (iii) directly
for extensions on the same space, by the Schur argument above, and
obtains an equality \(\pi'=\chi\pi\) rather than an equivalence. That
route is derived. Here \(N\) plays the role of
\(\widetilde Z\widetilde M^{n}\), and the scalar property replaces
Mezo's appeal to Schur's lemma for \(\rho'\). The module does not treat
part (i), the finiteness of the set of characters, Lemma 4.2 or
Step 4.
