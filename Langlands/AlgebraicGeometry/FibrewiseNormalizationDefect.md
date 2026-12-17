# The equivariant normalization defect on geometric fibres

This file turns the pointwise expression `equivariantNormalizationDefect` of
`Langlands.AlgebraicGeometry.EquivariantNormalizationDefect` into a function on
the geometric points of the base of a family. Let \(f:Y\to U\) be a morphism of
schemes, \(\Gamma\) a group acting on \(Y\) by automorphisms over \(U\), and
\(L\) an abelian group (a lattice) with an action
\(\kappa:\Gamma\to\operatorname{Aut}_{\mathbb Z}(L)\). At a geometric point
\(a:\operatorname{Spec}K\to U\) the value is
\[
\dim_K\bigl(\mathfrak t_K\otimes_K
H^0(Y_a,\ \xi_*\mathcal O_Z/\mathcal O_{Y_a})\bigr)^{\Gamma},
\qquad \mathfrak t_K=\operatorname{Hom}_K(K\otimes_{\mathbb Z}L,K),
\]
for a normalization \(\xi:Z\to Y_a\) of the fibre
\(Y_a=Y\times_U\operatorname{Spec}K\) with a lift of the action of \(\Gamma\).

With \(Y\) the cameral curve over the Hitchin base, \(L\) the character lattice
of the maximal torus and \(\Gamma\) the Weyl group, this is the function
\(a\mapsto\delta_a\) of B. C. Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Publ. Math. IHÉS 111 (2010), Corollaire 4.9.4 (printed p. 70) and the
opening paragraph of §5.6 (printed p. 100); source
`ngo-2010-fundamental-lemma-published`. Here
\(\mathfrak t_K=\operatorname{Hom}(X^*(T),K)\) is the Lie algebra of the split
torus over \(K\).

## The toral representation

- `dualLatticeAction K κ`: the homomorphism
  \(\Gamma\to\operatorname{Aut}_K(\operatorname{Hom}_K(K\otimes_{\mathbb Z}L,K))\)
  sending \(g\) to the dual of the base change of \(\kappa(g^{-1})\), that is
  the contragredient of the base change of \(\kappa\).
- `dualLatticeAction_apply` (proved): \((g\cdot v)(1\otimes x)=v(1\otimes
  \kappa(g^{-1})x)\).

For the Weyl group of a root datum acting on its character lattice this is the
action `Langlands.Ngo.Local.lieAction`; the equality is
`Langlands.Ngo.Hitchin.dualLatticeAction_characterAction` in
`Langlands.Ngo.Hitchin.Delta`.

## The action on a fibre

For `ρ : Γ →* Aut (Over.mk f)` (automorphisms of \(Y\) in the category of
schemes over \(U\)) and \(a:\operatorname{Spec}K\to U\):

- `fibreAction f ρ K a`: the action of \(\Gamma\) on the scheme
  `pullback f a` \(=Y\times_U\operatorname{Spec}K\), the base change of
  \(\rho(g)\) along \(a\) (`Over.pullback a`), followed by the forgetful functor
  to schemes.
- `fibreAction_hom` (proved): it is an action over \(\operatorname{Spec}K\),
  i.e. compatible with the second projection `pullback.snd f a`.
- `fibreAction_fst` (proved): it is compatible with \(\rho\) through the first
  projection to \(Y\).

## The defect

- `fibreNormalizationDefects f ρ κ K a`: the set of natural numbers
  `equivariantNormalizationDefect K (pullback.snd f a) ξ (fibreAction f ρ K a) σ hσ _ (dualLatticeAction K κ)`
  for all schemes \(Z\), all \(\xi:Z\to Y_a\) with `IsCurveNormalization ξ`
  (module `Langlands.AlgebraicGeometry.CurveNormalization`: \(\xi\) finite,
  \(Z\) normal, and \(\xi\) an isomorphism over a dense open with dense inverse
  image), and all actions `σ : Γ →* Aut Z` with
  \(\sigma(g)\circ\xi=\xi\circ\rho_a(g)\) (`hσ`).
- `fibrewiseNormalizationDefect f ρ κ K a`: the infimum (`sInf`) of that set,
  hence \(0\) when the set is empty.

The infimum only removes the choice of the normalization and of the lift. When
the fibre is reduced and Noetherian, a normalization exists, any two are
isomorphic over \(Y_a\) by a unique isomorphism, and the action lifts uniquely
(`Langlands.AlgebraicGeometry.CurveNormalizationStatement` and
`Langlands.AlgebraicGeometry.NormalizationActionStatement` state these facts),
so all elements of the set coincide and the infimum is the defect of the
normalization. This file does not prove that the set is a singleton; it only
makes the definitions.

As for `equivariantNormalizationDefect`, the dimension is `Module.finrank`,
which is \(0\) for an infinite-dimensional space; when \(L\) is a finitely
generated free \(\mathbb Z\)-module, \(Y_a\) is proper over \(K\) and \(\xi\) is
finite, the space is finite-dimensional.
