# Adelic norm-one tori as centralizers of regular elliptic points of SL₂

The module `Langlands.Stabilization.Elliptic.SL2.TorusCentralizer` identifies the
centralizer in `SL₂(𝔸_F)` of a regular elliptic adelic point with the adelic points of
the norm-one torus of the corresponding quadratic algebra, once a transporter from the
diagonal torus point is chosen. This is the standard fact that the centralizer of a
regular semisimple element of `SL₂` is a maximal torus, here in the explicit form
used for the regular elliptic sum: a point `z` of the norm-one torus
`Torus d = {a + b√d : a² - d b² = 1}` is embedded by `embed d` as the matrix
`!![a, b; d b, a]`, and conjugation by `g ∈ GL₂(𝔸_F)` carries the embedded torus onto
the centralizer of `g · embed d z · g⁻¹`.

## Conjugation of determinant-one matrices

For a commutative ring `R`:

- `conjSL g : SL(2, R) →* SL(2, R)` is `M ↦ g M g⁻¹` for `g : GL (Fin 2) R`, with
  `conjSL_val`, `toGL_conjSL`, `conjSL_mul_apply`, `conjSL_one_apply`,
  `conjSL_inv_conjSL`, `conjSL_conjSL_inv` and `conjSL_toGL` (for a determinant-one
  `s` it is conjugation `s M s⁻¹` in `SL₂`).
- `transports_iff`: `Transports x y g` (from `Langlands.Stabilization.Elliptic.SL2.AdelicTrace`)
  holds exactly when `conjSL g x = y`.
- `commute_of_conjSL_eq` and `conjSL_eq_of_commute`: `conjSL g` fixes `M` exactly when
  `g` commutes with `M` in `GL₂`.
- `continuous_conjSL`: over a topological ring the conjugation is continuous.
- `reflection` is `diag(1, -1)`, and `conjSL_reflection_embed` shows that conjugation by
  it sends `embed d w` to `embed d w⁻¹`.
- `conjSL_embed_of_commute`: if `g` commutes with `embed d z` and the coefficient `b` of
  `z` is a unit, then `g` fixes every `embed d w` under conjugation. The proof uses
  `commute_toGL_embed_iff` of `Langlands.Endoscopy.EllipticSL2.RegularProof`, which
  writes such a `g` as the multiplication matrix of an element of `Extension d`, and the
  commutativity of `Extension d`.

## The torus inside the adelic centralizer

Over a number field `F`, with `d : F`:

- `adelicCoordinates F` is the isomorphism of topological groups between the adelic
  points of `SL₂` and `SL(2, 𝔸_F)`, the case `Fin 2`, `F`, `𝔸_F` of
  `GroupScheme.SpecialLinear.affinePointsHomeomorph`; `adelicCoordinates_apply`
  identifies it with the matrix coordinates `coordinates F (Adeles F)`.
- `torusEmbed d` sends an adelic point of the norm-one torus scheme `schemeTorus d` to
  `embed` of its coordinates in `Torus (algebraMap F (Adeles F) d)` (`torusEmbed_apply`).
  `torusEmbed_eq` shows that it is the matrix of the point composed with the closed
  immersion `schemeEmbed d`, which gives `continuous_torusEmbed`; it is injective
  (`torusEmbed_injective`).
- `torus_mul_comm` and `torusCommGroup d`: the adelic points of the torus form a
  commutative group.
- `centralizerHom g` is `w ↦ (adelicCoordinates F)⁻¹ (g · torusEmbed d w · g⁻¹)`, a
  continuous (`continuous_centralizerHom`) injective (`centralizerHom_injective`)
  homomorphism with `coordinates_centralizerHom`.

Fix `zA : Torus (algebraMap F (Adeles F) d)`, `g : GL (Fin 2) (Adeles F)` and an adelic
point `x` with `conjSL g (embed _ zA) = coordinates F (Adeles F) x`.

- `centralizerHom_mem`: `centralizerHom g` lands in the centralizer
  `twistedCentralizer (MonoidHom.id _) x`, because the embedded torus is commutative.
- `centralizerHom_surjective`: if the coefficient `b` of `zA` is a unit, every element of
  the centralizer is in the image. Conjugating back by `g⁻¹` gives a matrix commuting
  with `embed _ zA`, which `commute_embed_iff` of
  `Langlands.Endoscopy.EllipticSL2.RegularProof` writes as `embed _ u` for a torus
  point `u`.
- `centralizerEquiv hb hg` is the resulting isomorphism of topological groups between
  the adelic torus points and the centralizer of `x`, with `centralizerEquiv_apply`. The
  inverse is continuous by the open mapping theorem for topological groups,
  `MonoidHom.isOpenMap_of_sigmaCompact` of `Mathlib.Topology.Algebra.Group.OpenMapping`:
  the centralizer is closed (`isClosed_twistedCentralizer`) and so locally compact, and
  the adelic points of the torus are σ-compact. The instance arguments
  `IsAffine` and `LocallyOfFiniteType` provide the topology and these properties.
- `centralizerHom_eq_of_conjSL_eq`: two transporters of the same regular point `zA`
  give the same homomorphism `centralizerHom`, since `g⁻¹ g'` commutes with `embed _ zA`
  and so, by `conjSL_embed_of_commute`, fixes the whole embedded torus.
- `conjSL_mul_reflection` and `centralizerHom_mul_reflection`: if `g` transports
  `embed _ zA⁻¹` to `x`, then `g · diag(1, -1)` transports `embed _ zA` to `x`, and
  `centralizerHom (g * reflection)` is `centralizerHom g` composed with inversion of the
  torus.
