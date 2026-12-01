# The local centralizer isomorphism on values of rational polynomials

Let `F ⊂ K` be fields, `A` an `F`-algebra, `Δ` a `K`-algebra and
`t : K ⊗_F A ≃ Δ` an isomorphism of `K`-algebras. For a polynomial `P ∈ F[X]` write `P_K` for
its image in `K[X]`.

* `chart_one_tmul_aeval_map`: for `g' ∈ A`, `t(1 ⊗ P(g')) = P_K(t(1 ⊗ g'))`. It is an
  instance of `Polynomial.map_aeval_eq_aeval_map` for the ring homomorphism `a ↦ t(1 ⊗ a)`,
  which is compatible with the scalar maps.

The matrix counterpart, that for `g ∈ M_n(F)` the image of `P(g)` in `M_n(K)` is `P_K`
evaluated at the image of `g`, is the Library's
`Langlands.BushnellKutzko.aeval_matrix_map_map` at the coefficient homomorphism `F → K`
(module `Langlands.BushnellKutzko.PureStratumTopNonsplitProof`).

* `Corresponds.centralizerEquiv_apply_rational_aeval`: let `K` be a nonarchimedean local
  field of characteristic zero, `Δ` a central division algebra over `K` with its module
  topology, and let `γ ∈ GL_n(K)` and `γ' ∈ Δˣ` correspond, where `γ` is the image of
  `g ∈ M_n(F)` and `γ'` has value `t(1 ⊗ g')`. If an element `u` of the centralizer of `γ` in
  `GL_n(K)` is the image of `P(g)`, then `Corresponds.centralizerEquiv` sends `u` to the unit
  with value `t(1 ⊗ P(g'))`. It follows from `Corresponds.centralizerEquiv_apply_aeval`
  applied to `P_K`, together with the two evaluation identities above.

This compatibility is derived in the Library; it is not quoted from a source. It relates the
local identification of centralizers to the rational points of the global centralizers, and is
used when the centralizer measures of corresponding rational elements are compared place by
place. The local identification transports measures as in Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples p-adiques*, 1984, §B.2.a (printed p. 83), and
Badulescu, *Correspondance de Jacquet–Langlands pour les corps locaux de caractéristique non
nulle*, 2002, §6 (printed p. 746).
