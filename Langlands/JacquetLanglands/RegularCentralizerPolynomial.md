# Centralizers of matching regular elements consist of polynomials

Let `F` be a field and `g ∈ GL_n(F)` regular elliptic: its characteristic polynomial is
separable and irreducible.

* `exists_aeval_eq_of_commute_regularElliptic`: every `n × n` matrix commuting with `g` is
  `P(g)` for a polynomial `P ∈ F[X]`.

  Proof. The characteristic polynomial is irreducible, monic and annihilates `g`, so it is
  the minimal polynomial, of degree `n`. The powers `1, g, …, g^{n-1}` are linearly
  independent (`linearIndependent_pow`) and commute with `g`. The space of matrices commuting
  with `g` is the kernel of `adjointDefect g`, of dimension `n` by `finrank_ker_adjointDefect`.
  Hence the powers span it.

Now let `F` have characteristic zero, let `D` be a central division algebra over `F`, and let
`g' ∈ Dˣ` correspond to `g` (`Corresponds F D g g'`: `g` is regular elliptic, the reduced
characteristic polynomial of `g'` is separable and equals the characteristic polynomial of
`g`).

* `Corresponds.centralizerAlgebraEquiv_aeval`: the isomorphism
  `Corresponds.centralizerAlgebraEquiv` of the centralizer algebras of `g` and `g'` sends an
  element with value `P(g)` to the element with value `P(g')`. It is an `F`-algebra
  homomorphism sending `g` to `g'`.
* `Corresponds.exists_aeval_eq_of_commute`: every element of `D` commuting with `g'` is
  `P(g')` for a polynomial `P`. It is the image under the isomorphism of a matrix commuting
  with `g`, which is a polynomial in `g`.
* `Corresponds.centralizerEquiv_apply_aeval`: for a nonarchimedean local field `F` and the
  module topology on `D`, the isomorphism of topological groups `Corresponds.centralizerEquiv`
  between the centralizers of `g` in `GL_n(F)` and of `g'` in `Dˣ` sends a unit with value
  `P(g)` to the unit with value `P(g')`.

These statements are derived from the Library's construction of
`Corresponds.centralizerAlgebraEquiv`. For corresponding elements `g` and `g'`, which have the
same (reduced) characteristic polynomial, the source fact is the isomorphism `F[g] ≃ F[g']` of
the generated fields sending `g` to `g'` (Badulescu, *Correspondance de Jacquet–Langlands pour
les corps locaux de caractéristique non nulle*, Ann. Sci. École Norm. Sup. 35 (2002), §6,
printed p. 746). The description of both centralizers as the units of `F[X]/(P_g)`, with
`P(g) ↔ P(g')`, follows from it by polynomial evaluation. This algebraic identification is
distinct from the matching criterion of Deligne–Kazhdan–Vignéras, *Représentations des algèbres
centrales simples p-adiques*, 1984, §B.2.a, printed p. 83: the condition, used in the trace
comparison, that orbital integrals agree at corresponding elements and extend by zero.
