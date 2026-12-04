# Kubota's cocycle on SL₂

This module defines Kubota's factor set on \(\mathrm{SL}_2(F)\) for an arbitrary
field \(F\) and an arbitrary Steinberg symbol, and the central extension of
\(\mathrm{SL}_2(F)\) that it defines. It identifies the factor set with
Matsumoto's \(\mathrm{SL}_2\) factor of a Steinberg cocycle, which gives Kubota's
factor set relation and a lift of the Steinberg group of \(\mathrm{SL}_2\), and it
compares the covers of two symbols related by a homomorphism of coefficient groups.

## Source

T. Kubota, *Topological covering of SL(2) over a local field*, J. Math. Soc.
Japan 19 (1967), pp. 114–121, source ID `kubota-1967-topological-covering-sl2`,
SHA-256 `05a9e91bc8a2a7030163941d3cc5d1709c95979bcf08def60aec0e1019e0f92c`
(PDF page = printed page − 113). On printed p. 114 Kubota takes a local field
\(F \ne \mathbb{C}\) (a completion of a number field) containing the \(m\)-th
roots of unity and the Hilbert symbol \((\alpha, \beta)\) of degree \(m\). For
\(\sigma = \begin{pmatrix}\alpha & \beta \\ \gamma & \delta\end{pmatrix}\) in
\(\mathrm{SL}_2(F)\) he puts \(x(\sigma) = \gamma\) if \(\gamma \ne 0\) and
\(x(\sigma) = \delta\) if \(\gamma = 0\), defines

(2) \(a(\sigma, \tau) = (x(\sigma), x(\tau))\,(-x(\sigma)^{-1}x(\tau), x(\sigma\tau))\),

and states in his theorem that it satisfies the factor set relation

(3) \(a(\sigma, \tau)\, a(\sigma\tau, \rho) = a(\sigma, \tau\rho)\, a(\tau, \rho)\)

and defines an \(m\)-fold topological covering of \(\mathrm{SL}_2(F)\).

Here the field \(F\) is any field and the Hilbert symbol is replaced by any
`SteinbergSymbol F A` with values in a commutative group \(A\): a
bimultiplicative map \(s\) on \(F^\times \times F^\times\) with
\(s(a, b) = 1\) whenever \(a + b = 1\). Formula (2) makes sense for every such
\(s\), and this module proves relation (3) for every such \(s\). It does not
treat the topology of the cover or its non-triviality (Kubota §§2–3).

## Declarations

- `kubotaSteinbergCocycle s` is the Steinberg cocycle
  \((a, b) \mapsto s(a, b)^{-1}\) (`kubotaSteinbergCocycle_apply`). Matsumoto's
  relations (S1)–(S3), namely the cocycle identity, \(c(1, 1) = 1\) with
  \(c(a, b) = c(a^{-1}, b^{-1})\), and \(c(a, b) = c(a, (1 - a) b)\) for
  \(a \ne 1\), follow from bimultiplicativity and \(s(a, 1 - a) = 1\), as in
  Matsumoto's Lemma 5.6.
- `kubotaFactor s g h` is Kubota's formula (2) (`kubotaFactor_apply`), with
  \(x\) the Library's `sl2BruhatUnit`: the lower-left entry when it is nonzero,
  otherwise the lower-right entry, which is then a unit because the determinant
  is one.
- `kubotaFactor_eq_sl2Factor`: `kubotaFactor s` equals
  `(kubotaSteinbergCocycle s).sl2Factor`. The factor `SteinbergCocycle.sl2Factor`
  is the formula \(c(\chi(g), \chi(h))^{-1}\, c(\chi(gh), -\chi(g)^{-1}\chi(h))\)
  of Matsumoto's Corollary 5.12(a). For \(c = s^{-1}\) its first term is
  \(s(\chi(g), \chi(h))\), and its second term becomes Kubota's second term by
  the antisymmetry \(s(b, a) = s(a, b)^{-1}\) (`SteinbergSymbol.swap`). So
  Kubota's factor set for \(s\) is Matsumoto's for the cocycle \(s^{-1}\), the
  inverse of Matsumoto's factor set for the cocycle \(s\).
- `kubotaFactor_cocycle` is Kubota's relation (3); it follows from
  `SteinbergCocycle.sl2Factor_cocycle`. `kubotaFactor_one_one` is the
  normalization \(a(1, 1) = 1\).
- `kubotaCocycle s` is the normalized central two-cocycle
  `(kubotaSteinbergCocycle s).sl2CentralTwoCocycle`, whose values are
  `kubotaFactor s` (`kubotaCocycle_apply`). `KubotaCover s` is its
  extension, with underlying set \(A \times \mathrm{SL}_2(F)\), and
  `kubotaGroupExtension s` is the group extension of \(\mathrm{SL}_2(F)\) by
  \(A\) given by `CentralTwoCocycle.groupExtension`.
  `kubotaCover_inl_mem_center` says that the image of \(A\) is central.
- `kubotaSteinbergLift s` is `SteinbergCocycle.sl2SteinbergLift` for
  \(s^{-1}\): the homomorphism from the Steinberg group
  `TypeASteinbergGroup 1 F` of \(\mathrm{SL}_2\) to `KubotaCover s` that sends
  each root generator to the section at its transvection
  (`kubotaSteinbergLift_rootGenerator`). It lies over the matrix projection
  (`projection_comp_kubotaSteinbergLift`).
  `kubotaSteinbergLift_torusDefect` computes the image of the torus defect
  \(h(a)h(b)h(ab)^{-1}\) at the upper root as the central element
  \(s(a, b)^{-1}\); this is `SteinbergCocycle.sl2SteinbergLift_torusDefect`
  for the cocycle \(s^{-1}\).
- For a homomorphism \(f : A \to B\) and a symbol \(t\) with
  \(t(a, b) = f(s(a, b))\), `kubotaFactor_map` says that Kubota's factor set
  for \(t\) is \(f\) applied to that for \(s\). `kubotaCoverMap s f t hst` is
  the homomorphism \((a, g) \mapsto (f(a), g)\) from `KubotaCover s` to
  `KubotaCover t` (`kubotaCoverMap_left`, `kubotaCoverMap_right`). It sends
  the included coefficient \(a\) to \(f(a)\) (`kubotaCoverMap_inl`), preserves
  the sections and the projection (`kubotaCoverMap_sectionMap`,
  `projection_kubotaCoverMap`), commutes with the Steinberg lifts
  (`kubotaCoverMap_comp_kubotaSteinbergLift`), is onto when \(f\) is onto
  (`kubotaCoverMap_surjective`), and its kernel is the image of \(\ker f\) in
  the centre (`ker_kubotaCoverMap`). Hence, when \(f\) is onto, the cover for
  \(t\) is the quotient of the cover for \(s\) by the image of \(\ker f\), that
  is, its push-out along \(f\); this module does not construct that
  isomorphism.
- `kubotaMilnorMap s` is the case of the Milnor symbol `MilnorK2.symbol F` and
  \(f\) = `MilnorK2.lift s`: the homomorphism from Kubota's cover with
  coefficients in \(K_2(F)\) to Kubota's cover for \(s\). It sends the included
  element \(k\) of \(K_2(F)\) to `MilnorK2.lift s k` (`kubotaMilnorMap_inl`)
  and preserves the projection (`projection_kubotaMilnorMap`).

## Comparison with Brylinski–Deligne

In J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
K₂*, Publ. Math. IHÉS 94 (2001), §11.1, (11.1.4)–(11.1.5) on p. 73 (source ID
`brylinski-deligne-2001-central-extensions`, SHA-256
`24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`), the
extension of \(\mathrm{SL}_2\) by \(K_2\) attached to a quadratic form \(Q\)
on the coroot lattice has Steinberg cocycle
\(c(\alpha^\vee(a), \alpha^\vee(b)) = \{a, b\}^{Q(\alpha^\vee)}\) on the torus,
where \(c\) is defined by
\(\theta(h_1)\, \theta(h_2) = \theta(h_1 h_2)\, c(h_1, h_2)\) for the section
\(\theta(h) = \widetilde{hn}\,\tilde n^{-1}\) over the torus (written \(s[n]\)
there), here at \(n = \begin{pmatrix}0 & 1\\ -1 & 0\end{pmatrix}\). In \(\mathrm{SL}_2\),
\(\alpha^\vee(a)\, n = \begin{pmatrix}0 & a\\ -a^{-1} & 0\end{pmatrix}\) is the
image of the Steinberg group's element \(w(a)\), so this section at
\(\alpha^\vee(a)\) corresponds to Steinberg's \(h(a) = w(a)\,w(-1)\), and
the cocycle \(c\) to the torus defect \(h(a)h(b)h(ab)^{-1}\).
`kubotaSteinbergLift_torusDefect` says that in `KubotaCover s` this defect is
\(s(a, b)^{-1}\), the value at \(\{a, b\}^{-1}\) of the map
\(K_2(F) \to A\) induced by \(s\). Under this correspondence Kubota's cover
for \(s\) has the torus cocycle of the form with \(Q(\alpha^\vee) = -1\),
pushed out along the map induced by \(s\); equivalently, that of
\(Q(\alpha^\vee) = 1\), pushed out along the map induced by the symbol
\(s^{-1}\). This module proves the torus-defect formula only; it neither
formalizes this correspondence nor constructs an isomorphism with a
Brylinski–Deligne extension.

## Matsumoto's factor

The relations (S1)–(S3) are Matsumoto's Proposition 5.5 (printed p. 26) and
the definition of a Steinberg cocycle after Lemma 5.6 (printed p. 28). The
section normalization and the factor formula used through
`SteinbergCocycle.sl2Factor` are those of H. Matsumoto, *Sur les sous-groupes
arithmétiques des groupes semi-simples déployés*, Ann. Sci. ENS (4) 2 (1969),
printed p. 31, Corollary 5.12(a) (source ID
`matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`; PDF page
= printed page + 1). After that corollary Matsumoto notes that Kubota had
proved part (a) directly when \(F\) is a local field and the cocycle is the
norm residue symbol.
