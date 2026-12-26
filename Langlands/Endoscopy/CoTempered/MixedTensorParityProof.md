# Good type for the replacement blocks: proof

`Langlands.Endoscopy.CoTempered.mixedTensorParity` proves
`Langlands.Endoscopy.CoTempered.MixedTensorParityStatement` (module
`Langlands.Endoscopy.CoTempered.MixedTensorParity`, whose page describes the statement and
its source). Fix a realized packet case `c`, a tensor catalog `M`, packet coordinates `A`
and block names `block` with `MixedKeys.TensorTraces c block`. Write `x = c.pres.residual`
for the key of the inducing presentation and `D = familyConj x.G` for its conjugation data.
For a Weil label `b` and positive lengths `l, m` let `Q_{l,m}` be the matrix
representation `B.block x.G x.field_eq (block (b,l,m))` of the Arthur source
`(W × SL₂) × SL₂`.

The argument uses two standard facts: the irreducible algebraic representation `S_n` of
`SL₂(ℂ)` carries an invariant bilinear form of sign `(-1)^(n-1)` (orthogonal for odd `n`,
symplectic for even `n`), and the sign of a tensor product of forms is the product of the
signs. The good-type condition of the catalog, `TensorCatalog.good`, is the existence of a
`D`-invariant form of the sign `x.G.blockSign` on the block.

## The sign of `S_n` (`MixedTensorParity.sym_sign`)

`sym_sign n` proves `HasParity (.untwisted SL₂) (arthurHom n) ((-1)^(n-1))`. By
`arthurEntry_dual_simConj` the contragredient of `arthurHom n` is simultaneously conjugate
to it, which gives an invertible matrix `P` with `S(g)ᵀ P S(g) = P` for all `g`, where
`S = arthurHom n`. By `parityMatrix` it suffices to show `Pᵀ = (-1)^(n-1) P`.

In the monomial basis indexed by `0, …, n-1`, a monomial matrix `S(g)` sending the basis
vector `e_j` to `v_j e_{k(j)}` turns invariance into `v_i P_{k(i),k(j)} v_j = P_{ij}`.

- For the torus element `arthurTorus = diag(2, 1/2)`, `arthurEntry_torus` gives `k = id`
  and `v_j = 2^(n-1-j) / 2^j`. If `P_{ij} ≠ 0` then `2^(n-1-i) 2^(n-1-j) = 2^i 2^j`, so
  `i + j = n - 1`: `P` is supported on the antidiagonal.
- For the Weyl element `arthurWeyl`, `arthurEntry_weyl` gives `k = Fin.rev` and
  `v_j = (-1)^j`. For `i + j = n - 1` one has `rev j = i` and `rev i = j`, so invariance
  at `(j, i)` reads `(-1)^j P_{ij} (-1)^i = P_{ji}`, that is `P_{ji} = (-1)^(n-1) P_{ij}`.

Off the antidiagonal both entries vanish, which gives `Pᵀ = (-1)^(n-1) P`.

## Change of the two lengths (`MixedTensorParity.change_parity`)

Let `P` and `Q` be matrix representations of a group `Γ` with conjugation data `D`, `Q`
irreducible, and `HasParity D P χ`. Let `f, g : Γ →* SL₂` be invariant under `D.c` with
`f D.d = g D.d = 1`, and assume `tr Q(z) = tr P(z) · tr S_l(f z) · tr S_m(g z)` for all `z`.
Then `HasParity D Q (χ (-1)^(l-1) (-1)^(m-1))`.

`HasParity.pullback` (with `t = 1`) pulls `sym_sign l` and `sym_sign m` back along `f` and
`g`. Two applications of `HasParity.tensor` give the sign `χ (-1)^(l-1) (-1)^(m-1)` on the
Kronecker product `T = (P ⊗ S_l ∘ f) ⊗ S_m ∘ g`. By `trace_tensorMatrix` and the trace
hypothesis, `T` and `Q` have the same trace; at `z = 1` this gives equal degrees.
`irreducibleCharacterComparison` then gives an equivalence from `matrixObject Q` to
`matrixObject T`, and `HasParity.pull` transports the sign to `Q`.

## The occurrence of a label (`MixedTensorParity.label`)

Let `(b, n) ∈ c.X.φ₀`. Since `c.X.φ₀` is the multiset of the pairs (label, Arthur
dimension) of the blocks of the inducing presentation, there is a block `j` of
`B.P x` with label `b` and Arthur dimension `n`; in particular `b` is relevant.

1. *Trace formulas.* `TensorTraces` at the key `x` with the coordinates `c.T.field₀`,
   together with `trace_arthurHom_one`, gives
   `tr Q_{l,m}(z) = tr Q_{1,1}(z) · tr S_l(d) · tr S_m(s)` for `z = ((w,d),s)`, where the
   special linear coordinates are the projections `fstSL` and `sndSL`. At the point
   `clean z = ((w,1),1)` it gives `tr Q_{1,n}(clean z) = n · tr Q_{1,1}(z)`.
2. *The original block.* `original_of_tensor`, applied to the trace catalog
   `starCatalog A M.toBlockModels M.compatible`, identifies `block (b,1,n)` with the
   block `j`, which has good type by `(B.P x).good j`. By `TensorCatalog.good_fixed` it is
   fixed by `dualConj`, so `TensorCatalog.dual` gives `tr Q_{1,n}(z) = tr Q_{1,n}((D.c z)⁻¹)`.
3. *A sign at lengths `(1,1)`.* Since `clean ((D.c z)⁻¹) = (D.c (clean z))⁻¹`
   (`clean_conj`), step 1 and cancellation of `n ≠ 0` give
   `tr Q_{1,1}(z) = tr Q_{1,1}((D.c z)⁻¹)`. As `Q_{1,1}` is irreducible
   (`TensorCatalog.irreducible`), `ShapeParity.exists_hasParity` gives a sign `χ` with
   `HasParity D Q_{1,1} χ`.
4. *All lengths.* Neither conjugation data in `familyConj` moves the two `SL₂`
   coordinates, and `D.d` has trivial `SL₂` coordinates, checked by cases on `x.G`. So
   `change_parity` applies to `fstSL` and `sndSL` and gives
   `HasParity D Q_{l,m} (χ (-1)^(l-1) (-1)^(m-1))` for all `l, m`.

## The two conclusions

*Self-duality at `(1,1)`.* The pairing of `HasParity D Q_{1,1} χ` makes `Q_{1,1}`
conjugate self-dual (`conjugateDualityPairing`), and `TensorCatalog.self_iff` turns this
into `B.C.dualConj (block (b,1,1)) = block (b,1,1)`.

*Good type.* The hypothesis `allowed c b ((l + m - 1) % 2)` provides an occurrence
`(b, n) ∈ c.X.φ₀` with `n % 2 = (l + m - 1) % 2`. By step 2 and `TensorCatalog.good`,
`Q_{1,n}` has the sign `x.G.blockSign`, and by step 4 it has the sign `χ (-1)^(n-1)`.
`HasParity.unique` for the irreducible `Q_{1,n}` gives `χ (-1)^(n-1) = x.G.blockSign`.
Since `l, m, n ≥ 1`, the congruence gives `(l-1) + (m-1) ≡ n-1 (mod 2)`, so the sign of
`Q_{l,m}` from step 4 is `χ (-1)^(n-1) = x.G.blockSign`. `TensorCatalog.good` then gives
`B.C.goodType (B.P x).group (block (b,l,m))`.

`mixedTensorParity` assembles the two conclusions from `label`.

The Lean proof depends only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`.
