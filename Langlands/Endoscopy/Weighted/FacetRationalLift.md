# Rational lifts of simultaneous fixed residues: proof

Module `Langlands.Endoscopy.Weighted.FacetRationalLift`.

It proves `Langlands.Endoscopy.Weighted.Facet.LiftGradeStatement` (stated in
`Langlands.Endoscopy.Weighted.FacetDescent`) as the theorem
`Langlands.Endoscopy.Weighted.Facet.LiftGrade.liftGrade`. The statement is about
a chart `C` that realizes a transport table `t`, a coordinate map
`f : C.Coordinates`, an admissible position `v` (`t.Position v`) and a depth
`d : ℚ`. It says that every element `z` of the common grade `t.grade v d` is
the leading term `f.leading v d X` of some rational Lie vector `X` in the
lattice `f.lattice v d`, so that `t.grade v d ≤ (f.leading v d).range`. This is
the inclusion opposite to `FixedGradeStatement`. `descent_of_pieces` combines
the two inclusions.

Notation: `Ω = SeparableClosure F`, `U = inertiaFixedField F` the maximal
unramified extension of `F` inside `Ω`, `k̄ = AlgebraicClosure k`, and
`q = Nat.card 𝓀[F]` the order of the residue field of `F`. For `P` a tame
grading, `P.graded.piece r` is the part of the tame field `B.tameField` of
valuation at least `r`, and `P.graded.reduce r` is its leading-term map to `k̄`.
`P.sectionAt r` is the section of that map given by multiplying a
Teichmüller lift by `B.power r`. The auxiliary lemmas live in the namespace
`Langlands.Endoscopy.Weighted.Facet.LiftGrade`.

## Galois action through coordinates

- `coord G` is the `Ω`-linear isomorphism `(Lie.finiteCoordinates G).equiv`
  from geometric Lie vectors to `Fin n → Ω`, where `n` is the rational
  dimension. Its naturality gives `coord_smul`:
  `coord G (σ • W) = σ ∘ coord G W` for `σ ∈ Gal(Ω/F)`.
- Hence `smul_eq_smul_of_coord`: two automorphisms that agree on the
  coordinates of `W` give the same `σ • W`, and `smul_eq_self_of_coord`: an
  automorphism fixing the coordinates fixes `W`.
- `coord_mem_of_fixed`: if `W` is fixed by the fixing subgroup of an
  intermediate field `E`, its coordinates lie in `E`. By `coord_smul` they are
  fixed by that subgroup, and `InfiniteGalois.fixedField_fixingSubgroup`
  identifies its fixed field with `E`.
- `smul_scalar`, `smul_add'` and `smul_sum'` express the semilinearity
  `σ • (c • W) = σ c • σ • W` and the additivity of the action, again through
  `coord_smul`.

## Multiplicativity of the tame grading

- `power_add`: `B.power (r + s) = B.power r * B.power s` for tame `r`, `s`
  and `r + s`. All three are powers of one root `B.root e` with
  `e = r.den * s.den` (`TameFrame.compatible`), and the exponents add.
- `mul_mem_piece`: `piece r * piece s ⊆ piece (r + s)`, since the valuation is
  additive.
- `reduce_mul`: the leading term of `x * y` at depth `r + s` is the product of
  the leading terms of `x` at `r` and `y` at `s`. If either factor has valuation
  strictly above its depth, both sides vanish (`P.graded.ker_reduce`). Otherwise both
  depths are tame (`P.graded.tame`), and `P.reduce_eq` writes each leading term
  as the residue of `x / B.power r`. The claim then follows from `power_add`.
- `reduce_one`: the leading term of `1` at depth `0` is `1`.

## Tame coefficients and leading terms

- `tameExpand C p` is the geometric vector `C.expand (B.geometricPoint p.1, 0)
  + ∑ a, p.2 a • C.root a` with toral coefficients `p.1` and root coefficients
  `p.2` in the tame field. It is additive, `B.tameField`-semilinear and
  injective (`tameExpand_injective`, from the injectivity of `C.expand` and of
  the inclusion of the tame field into `Ω`).
- `Lead P v d p z` says that each toral coefficient `p.1 χ` lies in
  `piece d` with leading term `z.1 χ`, and each root coefficient `p.2 a` lies
  in `piece (rootDepth v d a)` with leading term `z.2 a`. It is closed under
  sums (`lead_add`, `lead_sum`) and under multiplication by an element `c` of
  `piece 0`, which multiplies the leading terms by the leading term of `c`
  (`lead_smul`, from `reduce_mul`).
- `leading_of_lead`: if `Lead P v d (f.coords X) z` for a rational vector `X`,
  then `X ∈ f.lattice v d` and `f.leading v d X = z`. This is the definition of
  the lattice and of the leading term in coordinates.
- `Good C v d W z` says that `W = tameExpand C p` for some `p` with
  `Lead P v d p z`. `good_add`, `good_sum` and `good_smul_scalar` transfer the
  closure properties of `Lead`.

**Initial lift (`exists_lead`).** For `z ∈ t.grade v d` there is `p` with
`Lead P v d p z`. For the toral part, if `d` is not tame then `z.1 = 0` by the
first condition of the grade, and `0` works. If `d` is tame, `P.graded.reduce d`
is surjective (`P.reduce_surjective`). Since `z.1` is additive on the free
`ℤ`-module of characters, it lifts through this surjection
(`Module.projective_lifting_property`). For a root `a`, take `0` if
`rootDepth v d a` is not tame, where `z.2 a = 0` by the second condition of the
grade. Otherwise take `P.sectionAt (rootDepth v d a) (z.2 a)`, whose leading
term is `z.2 a` (`P.reduce_sectionAt`).

**Galois transport (`good_smul`).** If `z ∈ t.grade v d` and
`Good C v d W z`, then `Good C v d (g • W) z` for every `g ∈ Gal(Ω/F)`. By
`exists_realizedBy`, `g` restricts to an automorphism `σ` of the normal
extension `B.tameField/F` (`AlgEquiv.restrictNormal`), which is realized by a
tame operator `τ` (`TameFrame.existsUnique_operator`) whose residue part is
`B.residueAut g` (`TameFrame.realizes_iff`). Write
`W = tameExpand C p`. The realization `C.Realizes t` gives the transformation
of the toral part under `g` (`hC.tangent`), and multipliers `c a` in
`piece (t.shift τ a)` with leading term `t.residue τ a` and
`g • C.root a = c a • C.root (t.index τ a)` (`hC.multiplier`). So `g • W` is
`tameExpand C p'` with `p'.1 = σ ∘ p.1 ∘ (t.weight τ)⁻¹` and
`p'.2 b = c a * σ (p.2 a)` for `b = t.index τ a`. For the leading terms,
`σ` maps `piece r` to itself and acts on leading terms by `τ.onGrade r`
(`P.reduce_onPiece` with `tameEquivariance`). Together with `reduce_mul` this
gives leading terms `τ.onGrade d (z.1 χ)` at `t.weight τ χ` and
`t.residue τ a * τ.onGrade (rootDepth v d a) (z.2 a)` at `t.index τ a`. The
depth of the product is right because `t.Position v` gives
`t.shift τ a + rootDepth v d a = rootDepth v d (t.index τ a)`. The last two
conditions of `t.grade v d` say that these values are again `z.1` and `z.2`.

Two further facts are used below.

- `smul_tameExpand_of_fix`: an automorphism `g` fixing the tame field
  pointwise fixes every `tameExpand C p`. The operator `τ` realized by `g` is
  then also realized by the identity, so `hC.tangent` for `g` and for `1`
  shows that `g` fixes the toral part, and `hC.tame` says that `g` fixes every
  root vector `C.root a`.
- `sectionAt_zero_apply` and `sectionAt_zero_mem`: the depth-zero section
  `P.sectionAt 0 y` is the Teichmüller lift `P.teich y`, since
  `B.power 0 = 1` (`P.sectionAt_val`, `power_zero`). It lies in `U`, and
  `g (P.sectionAt 0 y) = P.sectionAt 0 (B.residueAut g y)` by
  `tameEquivariance` for the operator realized by `g`.

## Field-theoretic lemmas

- `card_stage_emb`: the single-root stage `U(ϖ_m) = Denominator.stage B m`,
  for `m` prime to the residue characteristic, has exactly `m` embeddings into
  `Ω` over `U`. The minimal polynomial of `ϖ_m = B.root m` over `U` is
  `X^m - ϖ`, where `ϖ` is the uniformizer of the frame
  (`TameFrame.minpoly_root`). It is separable because `m` is a unit and
  `ϖ ≠ 0`, and it splits in the separably closed field `Ω`, so
  `IntermediateField.card_algHom_adjoin_integral` counts `m` embeddings.
- `exists_extend`: every embedding over `U` of an intermediate field into `Ω`
  extends to an automorphism of `Ω` fixing `U`: `AlgHom.liftNormal` extends it
  to an endomorphism of `Ω`, which is bijective because `Ω` is algebraic over
  `F`.
- `exists_pow_fix`: for `g ∈ Gal(Ω/F)` and finitely many elements of `Ω`,
  some positive power of `g` fixes them all. They generate a finite extension
  `E` of `F`, which has only finitely many embeddings into `Ω`, so two powers
  `g^a` and `g^b` with `a < b` agree on `E`, and `g^(b-a)` fixes `E`.
- `apply_mem_inertiaFixedField`: automorphisms of `Ω` over `F` preserve `U`,
  which is normal over `F`.
- `exists_trace_one`: let `K` be algebraically closed and `s : K →+* K` a ring
  map with `s y = y^q`, where `q ≥ 2`. Then for each `f > 0` there is `θ` with
  `∑_{i<f} θ^(q^i) = 1` and `θ^(q^f) = θ`. The polynomial
  `∑_{i<f} X^(q^i) - 1` has coefficient `1` in degree `q^(f-1)`, so it is not
  constant and has a root `θ`. Applying `s` to `∑_{i<f} θ^(q^i) = 1` gives
  `∑_{i<f} θ^(q^(i+1)) = 1`, and comparing the two sums gives `θ^(q^f) = θ`.
  The additivity of `y ↦ y^q` comes from its being the ring map `s`.

## The averages

**Inertia average (`exists_good_inertia`).** There is `W` with
`Good C v d W z` that is fixed by every automorphism fixing `U` pointwise.
Start with `W₀ = tameExpand C p` from `exists_lead`. Its coordinates lie in the
tame field (`coord_mem_of_fixed` with `smul_tameExpand_of_fix`). By
`Denominator.exists_common_stage` they lie in one stage `U(ϖ_m)`. For each of
the `m` embeddings `ψ` of `U(ϖ_m)` over `U`, choose an automorphism `g_ψ`
extending it (`exists_extend`). By `good_smul` and `good_sum`,
`∑_ψ g_ψ • W₀` is good with leading term `m • z`. Since `m` is prime to the
characteristic of `k`, `c = P.sectionAt 0 (m⁻¹)` exists in `piece 0`, and by
`good_smul_scalar` the vector `W₁ = c • ∑_ψ g_ψ • W₀` is good with leading
term `z`. If `h` fixes `U`, then `h c = c` because `c ∈ U`. Moreover
`h • g_ψ • W₀ = g_{h∘ψ} • W₀`: both automorphisms agree on the coordinates of
`W₀`, which lie in `U(ϖ_m)` (`smul_eq_smul_of_coord`). Since `ψ ↦ h ∘ ψ` is a
permutation of the finite set of embeddings, `h • W₁ = W₁`.

**Frobenius trace (`exists_good_fixed`).** There is `W` with `Good C v d W z`
that is fixed by all of `Gal(Ω/F)`.

1. Take `W₁` from the inertia average. Its coordinates lie in `U`.
2. `exists_fixedField_arithmeticFrobenius` gives an arithmetic Frobenius `φ`
   of `U/F` whose powers are dense. `φ' = φ.liftNormal Ω` extends it.
   `B.residueAut φ'` is `y ↦ y^q` on `k̄` (`TameFrame.residueAut_apply`,
   `Descent.FiniteUnramified.fixedFieldIntegerAut`). Hence `B.residueAut (φ'^i)` is
   `y ↦ y^(q^i)`.
3. Let `f > 0` be such that `φ'^f` fixes the coordinates of `W₁`
   (`exists_pow_fix`). Let `θ ∈ k̄` be given by `exists_trace_one`, and let
   `θ₀ = P.sectionAt 0 θ` and `V = θ₀ • W₁`.
4. Let `W₂ = ∑_{i<f} φ'^i • V`. By `smul_scalar` and `sectionAt_zero_apply`,
   `φ'^i • V = P.sectionAt 0 (θ^(q^i)) • φ'^i • W₁`. By `good_smul`,
   `good_smul_scalar` and `good_sum`, `W₂` is good with leading term
   `(∑_{i<f} θ^(q^i)) • z = z`.
5. `φ'^f • V = V` because `θ^(q^f) = θ` and `φ'^f` fixes `W₁`. So the sum
   defining `W₂` is invariant under `φ'`, and `φ' • W₂ = W₂`.
6. The coordinates of `W₂` lie in `U` (`apply_mem_inertiaFixedField`). They
   generate a finite extension `E'` of `F` inside `U`. Every `g ∈ Gal(Ω/F)`
   agrees on `E'` with some `φ^n`, `n ∈ ℤ`, by density. Then
   `g • W₂ = φ'^n • W₂ = W₂` (`smul_eq_smul_of_coord`, and the stabilizer of
   `W₂` is a subgroup containing `φ'`).

## Descent

For `liftGrade`, let `W` be the fixed vector of `exists_good_fixed`, with
`W = tameExpand C p` and `Lead P v d p z`. Galois descent of geometric Lie
vectors (`GeometricLie.fixedEquiv`) gives a rational vector `X` whose
extension to `Ω` is `W`. The defining property of the coordinates (`f.spec`)
says that `tameExpand C (f.coords X)` is the extension of `X`. So
`tameExpand C (f.coords X) = tameExpand C p`, and `tameExpand_injective`
gives `f.coords X = p`. Then `leading_of_lead` shows that `X` lies in
`f.lattice v d` with leading term `z`.

The theorem depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.
