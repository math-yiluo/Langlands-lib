# Corresponding rational elements, their centralizers and their localizations

## Units of corresponding centralizers

Let `F` be a field of characteristic zero, `D` a central division algebra over `F`, and let
`g ∈ GL_n(F)` and `g' ∈ Dˣ` correspond (`Corresponds F D g g'`: `g` is regular elliptic and
its characteristic polynomial is the separable reduced characteristic polynomial of `g'`).

* `Corresponds.exists_aeval_units_of_commute_split`: for every invertible matrix `z`
  commuting with `g` there are a polynomial `P ∈ F[X]` and a unit `z'` of `D` with
  `P(g) = z` and `P(g') = z'`.
* `Corresponds.exists_aeval_units_of_commute_division`: for every unit `z'` of `D` commuting
  with `g'` there are a polynomial `P` and an invertible matrix `z` with `P(g) = z` and
  `P(g') = z'`.

Proof. The isomorphism `Corresponds.centralizerAlgebraEquiv` of the centralizer algebras sends
`P(g)` to `P(g')` (`Corresponds.centralizerAlgebraEquiv_aeval`), every matrix commuting with
`g` is a polynomial in `g` (`exists_aeval_eq_of_commute_regularElliptic`), and a ring
isomorphism preserves two-sided inverses; the inverse of a unit commuting with `g` or `g'`
commutes with it as well.

## Localization at a division completion

Let `K` be a field extension of a field `F`, `A` a central division algebra over `F`, `Δ` a
central division algebra over `K`, and `t : K ⊗_F A ≃ Δ` an isomorphism of `K`-algebras.

`corresponds_of_divisionChart`: let `g ∈ GL_n(F)` have separable characteristic polynomial
equal to the reduced characteristic polynomial of `g' ∈ Aˣ`. If `γ ∈ GL_n(K)` is the image of
`g` and `γ' ∈ Δˣ` has value `t(1 ⊗ g')`, then `Corresponds K Δ γ γ'`.

Proof. The characteristic polynomial of `γ` and the reduced characteristic polynomial of
`γ'` are both the image in `K[X]` of the characteristic polynomial of `g`
(`Matrix.charpoly_map`, `reducedCharpoly_in_completion_chart`); it is separable. Being the
separable reduced characteristic polynomial of an element of the division algebra `Δ`, it is
its minimal polynomial (`reducedCharpoly_eq_minpoly_of_separable`), hence irreducible. Note
that `g` itself is not assumed elliptic over `F`: irreducibility over `K` comes from `Δ`.

These statements are derived in the Library; they are not quoted from a source. They are the
algebra behind the correspondence of regular conjugacy classes and of their centralizers between
`GL_n` and a division algebra. Over a nonarchimedean local field, regular elliptic elements of two
inner forms correspond when they have the same (reduced) characteristic polynomial, and then the
fields they generate are isomorphic by the unique `F`-algebra isomorphism `F[g] ≃ F[g']` sending
`g` to `g'` (Badulescu, *Correspondance de Jacquet–Langlands pour les corps locaux de
caractéristique non nulle*, Ann. Sci. École Norm. Sup. 35 (2002), §6, printed p. 746). The
natural inclusion of conjugacy classes, which restricts to a bijection of regular elliptic
classes, is stated in Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
p-adiques*, 1984, Introduction §a, printed p. 33. Globally, the correspondence of rational
elements is used in the trace comparison of DKV §B.1.a (printed p. 78).
