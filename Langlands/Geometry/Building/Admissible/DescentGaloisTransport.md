# Coefficient transport of chart-torus squares

The apartment clause of an admissible map of enlarged buildings (Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach*, Definition 14.0.1(2)) asks for a homomorphism `φ` from a
maximal split torus `S` of the source group to a maximal split torus `S'` of the target. It must
satisfy `inn(h)⁻¹ ∘ f ∘ inn(g) = φ` on `S`, for points `g`, `h` relating the charts. In the Library
this is the identity `i ≫ inn(g) ≫ f = φ ≫ j ≫ inn(h)` of the condition `IsChartTorusMap`. This
module packages that identity as the predicate `IsChartSquare i j f g h φ` and shows how it
behaves under a change of coefficients.

## Contents

- `IsChartSquare.of_eq` replaces the points and the torus map by equal ones.
- `IsChartSquare.transport` transports a square along isomorphisms of the four groups that are
  compatible with `i`, `j` and `f`. The points are composed with the group isomorphisms
  (`innerIso_hom_comp`) and the torus map is conjugated by the torus isomorphisms.
- `IsChartSquare.baseChange` applies a base change functor to the square, using
  `baseChange_innerIso_hom` for the inner automorphisms.
- `IsChartSquare.baseChange_descent` combines the two. For a base endomorphism `a` with
  `a ≫ b = b`, the base change along `a` of a square between base changes along `b` is transported
  back by the canonical isomorphisms `descentBaseChangeIso b a ha`. The naturality of these
  isomorphisms (`descentBaseChangeIso_naturality`) gives the compatibility hypotheses.
  `IsChartSquare.baseChange_descent_of_eq` states the same with the target points given by
  equations.
- `IsChartSquare.galois` is the case of a field extension `K/k`, `σ ∈ Aut_k(K)` and maps `i`, `j`,
  `f` defined over `k`. If the square commutes over `K` with points `g`, `h` and torus map `φ`,
  then it commutes with the coefficient conjugates `σ(g)`, `σ(h)` (`rationalConjugate`) and the
  Galois transport `galoisHomTransport σ φ`. The proof specializes the descent case to
  `a = galoisBaseMap k K σ`. It uses `rationalConjugate_eq_baseChange_descent` for the points and
  `galoisHomTransport_eq_descent`, which holds by definition, for the torus map.
- `galoisRepresentation_comp_galoisHomTransport` says that the Galois transport of `φ` commutes
  with the Galois actions on cocharacter lattices: `σ(ν) ≫ σ(φ) = σ(ν ≫ φ)`.
  `cocharacterMapReal_galoisHomTransport` is the induced identity on the real cocharacter spaces
  `V(T) = X_*(T) ⊗ ℝ`. It is proved by induction on tensors.

These are the facts needed to show that Galois conjugation of an admissible map over the
maximal unramified extension, with the Galois-transported torus maps, is again admissible.
This is the semilinearity argument in the proof of KP Proposition 14.7.1.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Definition 14.0.1, printed
p. 490 (PDF p. 521), and Proposition 14.7.1, printed pp. 504–505 (PDF pp. 535–536).
