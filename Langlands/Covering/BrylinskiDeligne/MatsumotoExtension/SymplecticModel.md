# The torus cover of a Steinberg cocycle in symplectic type

The module `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.SymplecticModel`
constructs, for a Steinberg cocycle `c : SteinbergCocycle K A` and a root datum whose Cartan
matrix is `C_n`, a torus cover (`TorusCover`) whose Steinberg cocycle at the long simple root
is `c`. Matsumoto treats the symplectic case in *Sur les sous-groupes arithmétiques des groupes
semi-simples déployés*, §6, printed pp. 37–38. There he takes the cocycle `c` on the long
coroot and the bilinear symbol `c'(u,v) = c(u, v²)` of Proposition 5.7 on the short coroots,
in an ordered product over the simple roots. This module uses instead the `ε`-coordinates of
the symplectic group, in which the Weyl group acts by signed permutations. The lifts obtained
have the same cocycles: `c` on the long root and `(u,v) ↦ c(u, v²)` on the short roots.

## The `ε`-coordinates

Let `e : Δ ≃ Fin n` number the simple roots so that `⟨α_i, α_j^∨⟩ = C_n(e i, e j)` (`hC`), with
the Cartan matrix `CartanMatrix.C n` of Mathlib (`cartanC_apply`). The roots numbered
`0, …, n-2` are short and `n-1` is long. Assume the simple coroots span the cocharacter
lattice.

- `epsFund i` is the fundamental weight of the root numbered `i`, and
  `epsWt i = ω_i - ω_{i-1}` (with `ω_{-1} = 0`). `epsWt_pairing` computes its pairings with the
  simple coroots.
- `root_eq_short` and `root_eq_long`: `α_i = e_i - e_{i+1}` for short `i` and
  `α_{n-1} = 2 e_{n-1}`, as elements of `X`. Both sides have the same coordinates in the
  fundamental weight basis, by `epsWt_pairing` and the entries of `C_n`.
- `epsHom t i = t(e_i)` is the `ε`-coordinate of a torus point in simple-coroot coordinates
  (`epsHom_apply`). The coordinates of `h_j(w)` are `w` at `e j` and `w⁻¹` at `e j + 1` for a
  short root (`epsHom_mulSingle_short`), and `w` at `n-1` for the long root
  (`epsHom_mulSingle_long`). The root values are `ε_k/ε_{k+1}` and `ε_{n-1}²`
  (`rootValue_projV_short`, `rootValue_projV_long`).

## The cover

- `epsVal c t t' = ∏_i c(ε_i(t), ε_i(t'))`. It is a two-cocycle because `c` is one and `epsHom`
  is a homomorphism (`epsCocycle`). `epsVal_short_short`, `epsVal_long_long` and the mixed
  evaluations `epsVal_short_left`, … reduce it to one or two factors on coordinate vectors.
- `epsGauge c j u` is `c(u⁻¹, u)⁻¹` for short `j` and `1` for the long root.
  `epsLift j u = (epsGauge c j u, h_j(u))`.
- `epsLiftCocycle c j` is `symbolPowCocycle c.squareSymbol 1`, that is `(u,v) ↦ c(u, v²)`
  (Library's `SteinbergCocycle.squareSymbol`), for short `j`, and `c` for the long root.
- `epsLift_mul` is the multiplication law. For the long root the cocycle is `c` itself. For a
  short root the coefficient is `g(u) g(v) c(u,v) c(u⁻¹,v⁻¹)`. By
  `cocycle_inv_inv_mul` (two instances of the cocycle law:
  `c(u⁻¹,v⁻¹) c((uv)⁻¹,uv) c(v,u) = c(u⁻¹,u) c(v⁻¹,v)`) it equals `c(u,v)/c(v,u) · g(uv)`, and
  `c(u,v)/c(v,u) = c(u,v²)` (`SteinbergCocycle.square_right_eq_div`,
  `div_swap_eq_squareSymbol`). Identities in `A` are checked additively (`comm_group_eq`).
- `epsLift_comm` is the commutation rule. The commutator factor
  `∏_i c(ε_i z, ε_i s)/c(ε_i s, ε_i z)` is a product of square symbols, which are
  bimultiplicative. For the long root, `c((x²)⁻¹, v)⁻¹ = c(x, v²)` by the inversion law and
  `SteinbergCocycle.square_left_eq_square_right`.
- `epsExt` is the `TorusExt`, and `epsExt_cocycle` gives its cocycles.

## The operators act on the torus coordinate only

`epsExt_reflAut`: `θ_j(a, t) = (a, h_j(α_j(t)⁻¹) t)`. The first coordinate is unchanged
because `g(w) c(w, x) c(w⁻¹, wx) = 1` for a short root (one instance of the cocycle law) and
`c((x²)⁻¹, x) = 1` (`cocycle_inv_sq_self`) for the long root. (In `ε`-coordinates these
operators are the signed permutations of the symplectic Weyl group. The proofs use only the
formula above.) Consequently:

- `epsExt_wordAut_fst`: words in the operators keep the coefficient.
- `epsExt_reflAut_elt`: on `pureElt a y u = (a, y(u))`, the operator sends `y` to
  `y - ⟨α_j, y⟩ α_j^∨`.
- `epsExt_braid`: the braid relations. Checked on lifts as in `BilinearModel`, with the same
  rank-two `ring` identities for the cocharacter (`eps_step_fst`, `eps_step_snd`,
  `pureElt_congr`, `epsExt_lift_eq`).

## The torus part of Lemma 7.2(b)

`epsExt_braidSection_lift` proves the torus part of Matsumoto's Lemma 7.2(b):
`θ_σ(h̃_j(u)) = h̃_i(u)` whenever `σ j = i` for simple roots `i, j`.

- A short root `j` has the odd pairing `-1` with the next coroot (`cartanC_short_odd`), so
  `TorusExt.braidSection_lift_of_odd` applies to the braid relations `epsExt_braid`.
- For the long root, all pairings with simple coroots are even (`cartanC_long_even`), hence
  all pairings with all coroots are even (`even_pairing_of_simple`, using the simple-coroot
  basis `Langlands.RootDatum.simpleCorootBasis`). Weyl permutations preserve pairings
  (`pairing_weylPerm`). So a Weyl element sending the long simple root to a simple root sends
  it to a root with even pairings, which is the long root itself (`eq_of_weylPerm_long`).
- In that case `θ_σ` keeps the coefficient `1` of the lift, and the projection of
  `θ_σ(h̃_j(u))` is the coroot character of `σ(j) = j` (`proj_wordAut_lift`). Since
  `projV` is injective, `θ_σ(h̃_j(u)) = h̃_j(u)` (`epsExt_braidSection_lift`).

`epsCover` is the resulting `TorusCover`. `epsCover_cocycle_long`: its cocycle at the long
simple root is `c`.
