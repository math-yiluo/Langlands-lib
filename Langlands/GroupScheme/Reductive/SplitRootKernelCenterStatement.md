# The centre of a split reductive group is the common kernel of its roots

`Langlands.GroupScheme.SplitRootKernelCenterStatement.{u}` is the following
proposition. Let `k : Type u` be a field, `G` a group scheme over `Spec k` whose
structure map is affine (`[IsAffineHom G.X.hom]`), `T` a commutative group scheme
over `Spec k` and `i : T.toGrp ⟶ G` a homomorphism. Assume

- `IsConnectedReductive G`: \(G\) is smooth, affine and connected over \(k\), and
  its base change to an algebraic closure of \(k\) has trivial unipotent radical;
- `IsSplitTorus T.toGrp`, so \(T\) is a split torus \(D(M)\simeq\mathbb G_m^r\);
- `IsMaximalTorus i`, so \(T\) is a torus, \(i\) is a closed subgroup, and \(i\)
  factors through no strictly larger closed torus of \(G\).

Then for every scheme `U` over `Spec k` and every point `g : U ⟶ G.X`,

\[
g\in Z_G(U)\iff \exists\, t\in T(U),\ i(t)=g\ \text{and}\ \alpha(t)=1\ \text{for every}\ \alpha\in\Phi(G,T).
\]

Here:

- \(Z_G(U)\) is `(center G).carrier U`: the points `g` over `U` such that for every
  `a : U' ⟶ U` the restriction `a ≫ g` commutes with every point of `G` over `U'`.
  This is the functorial (scheme-theoretic) centre, tested on all schemes over
  `Spec k`, not only on affine or field-valued ones.
- \(i(t)\) is the composite `t ≫ i.hom.hom`.
- \(\Phi(G,T)\) is `roots i`: the nonzero characters \(\chi\in X^*(T)\) whose weight
  space `weightSpace i χ` is nonzero. This weight space is the subspace of the Lie
  algebra \(\mathrm{Lie}(G)(k)\) (the kernel `lieKernel` of reduction
  \(G(k[\varepsilon])\to G(k)\)) consisting of the \(X\) with
  \(\mathrm{Ad}(i(t))X_A=\chi(t)\,X_A\) for every \(k\)-algebra \(A\) and every
  \(t\in T(A)\). So the roots are the nonzero weights of \(T\) on
  \(\mathrm{Lie}(G)\).
- \(\alpha(t)\) is `characterLattice.pointCharacters T U t (.ofAdd α)`. A character
  `α : characterLattice T` is a homomorphism \(T\to\mathbb G_m\), and its value at
  \(t\) is the composite point of \(\mathbb G_m\) over \(U\), read as a unit of the
  global sections \(\Gamma(U,\mathcal O_U)\), an element of `(Γ(U.left, ⊤))ˣ`.

In other words, the closed subgroup
\(\bigcap_{\alpha\in\Phi}\ker(\alpha\colon T\to\mathbb G_m)\) of \(T\) represents the
centre of \(G\). The statement makes no assumption on the characteristic of `k`
and none on smoothness or connectedness of the centre: the kernel is taken with
its full scheme structure, so for example for \(\mathrm{SL}_p\) over a field of
characteristic \(p\) it is the non-reduced group \(\mu_p\).

## Source

Brian Conrad, *Reductive group schemes*, in *Autour des schémas en groupes*,
Panoramas et Synthèses 42–43 (2014), Theorem 3.3.4 on p. 98, with its proof on
pp. 98–99. These are the page numbers printed on the registered copy, which
numbers the pages of the article from 1; its PDF page numbers are the same.
Registered as `conrad-2014-reductive-group-schemes`. The theorem says that a
reductive group scheme has a reductive centre \(Z\) and that \(Z\) is the
scheme-theoretic centre \(Z_G\). Its proof reduces to a split maximal torus \(T\),
defines \(H=\bigcap_{\alpha\in\Phi}\ker(\alpha\colon T\to\mathbb G_m)\) over the
finite set \(\Phi\) of nontrivial weights of \(T\) on \(\mathrm{Lie}(G)\), shows that
\(H\) is central, and shows that every point of \(G\) over any \(S'\) centralizing
\(G_{S'}\) lies in \(T(S')\) and acts trivially on \(\mathrm{Lie}(G_{S'})\), hence
lies in \(H(S')\). This file states that conclusion over a base field, for a split
maximal torus, in the form "a point is central exactly when it lies in the common
kernel of the roots". Conrad presents the theorem as a special case of SGA 3,
Exp. XII, 4.11.

## Relation to other files

The following results of the Library were checked against this statement.

- `pointCharacters_root_eq_one_of_isCentral`, in
  `Langlands.GroupScheme.Reductive.SplitSemisimpleRootSpanSufficiency`. Its
  hypotheses: `k` a field; `G` over `Spec k` with `[IsAffineHom G.X.hom]` and
  `[LocallyOfFiniteType G.X.hom]`; `T` a commutative group scheme and
  `i : T.toGrp ⟶ G` an arbitrary homomorphism (no torus, maximality or
  reductivity hypothesis); a group scheme `Z` with `w : Z ⟶ T.toGrp` such that
  `IsCentral (w ≫ i)`; a test scheme `U` over `Spec k` with `[IsAffine U.left]`;
  `x : U ⟶ Z.X`; and `α ∈ roots i`. Conclusion:
  `characterLattice.pointCharacters T U (x ≫ w.hom.hom) (.ofAdd α) = 1`. It
  concerns only affine test schemes and only the direction from centrality to the
  vanishing of the roots.
- `centerInMaximalTorus`, in `Langlands.GroupScheme.Reductive.CenterInMaximalTorus`.
  Its hypotheses: `K` a field; `G` over `Spec K`; `T` a commutative group scheme;
  `IsConnectedReductive G`; `i : T.toGrp ⟶ G` with `IsMaximalTorus i`. No
  splitness of `T` is assumed. It constructs a `CenterInMaximalTorus i`: a
  commutative group scheme with a homomorphism `torusMap` to `T` whose composite
  with `i` satisfies `IsSchemeTheoreticCenter`. It places the full centre inside the
  maximal torus but does not describe it by roots.
- `splitTorus.isSchemeTheoreticCenter_rootKernelHom`, in
  `Langlands.GroupScheme.Reductive.RootKernelCenter`. Its hypotheses: `R` a
  commutative ring; `I` a finite type with decidable equality; `G` over `Spec R`
  with `[IsAffineHom G.X.hom]` and `[Smooth G.X.hom]`; a homomorphism
  `i : splitTorus (Spec R) I ⟶ G` from the coordinate split torus with
  `IsReductive G`, `IsClosedSubgroup i` and `IsFibrewiseMaximalTorus i`; a root
  datum `P : RootDatum J (I → ℤ) (I → ℤ)` with `IsFibrewiseRootDatumOf I G i P`
  (finite, reduced, and a root datum of `i` on every field-valued fibre); and for
  every root `α` a linear isomorphism of `exponentWeightSpace I G i (P.root α)`
  with `R`. Conclusion: `IsSchemeTheoreticCenter (rootKernelHom I G i P)`, where
  `rootKernelHom` is the inclusion of the kernel of all root characters of `P`.
  This is the conclusion of Conrad's Theorem 3.3.4 in a coordinate framework over
  a ring, with the roots supplied by a given root datum.

The present proposition is phrased instead with the field-level predicates
`IsConnectedReductive`, `IsSplitTorus`, `IsMaximalTorus` and `roots` used by
`SplitPinning`, for an arbitrary commutative group scheme `T` and with the roots of
`T` in `G` themselves.

This file states the proposition and does not prove it.
