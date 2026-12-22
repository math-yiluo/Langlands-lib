# Leading terms of rational Lie vectors satisfy the descent equations: proof

Module `Langlands.Endoscopy.Weighted.FacetFixedGradeProof`.

It proves `Langlands.Endoscopy.Weighted.Facet.FixedGradeStatement` (stated in
[`FacetDescent`](FacetDescent.md)) as the theorem
`Langlands.Endoscopy.Weighted.Facet.fixedGrade`. Let `C : Chart R P` realize
the transport `t`, and let `f : C.Coordinates` be tame coordinates. Take a
rational position `v` satisfying `t.Position v` and a rational depth `d`.
Every leading term `f.leading v d X` of a vector `X` of the lattice
`f.lattice v d` then lies in the common grade `t.grade v d`. That is, it
satisfies the four families of conditions of `Transport.grade`:

1. if `p = ringChar k` divides the denominator of `d`, the toral residue
   vanishes;
2. if `p` divides the denominator of `rootDepth v d a`, the residue in the
   root coordinate `a` vanishes;
3. for every `τ : TameOperator k` and every character `χ`, the toral residue
   at `t.weight τ χ` is `τ.onGrade d` of the toral residue at `χ`;
4. for every `τ` and every root `a`, the residue at `t.index τ a` is
   `t.residue τ a` times `τ.onGrade (rootDepth v d a)` of the residue at `a`.

Notation: `Ω = SeparableClosure F`, `T = B.tameField`, and `ϖ^r = B.power r`
the chosen rational powers of the uniformizer, for `r` with denominator prime
to `p`.

## Auxiliary facts on the tame grading

- `not_dvd_den_add`: if `p` divides neither `r.den` nor `s.den`, it does not
  divide `(r + s).den`, since `(r + s).den ∣ r.den * s.den`.
- `TameFrame.power_eq_root_zpow`: for an index `m` prime to `p` with
  `r.den ∣ m`, `ϖ^r = ϖ_m ^ ((m / r.den) * r.num)`. This follows from the
  compatibility `B.compatible` of the chosen roots.
- `TameFrame.power_add`: `ϖ^(r+s) = ϖ^r · ϖ^s`. All three powers are written
  with the single root `ϖ_m` for `m = r.den * s.den`, and the exponents agree
  because `(m / r.den) r.num = m r` in `ℚ`.
- `GradedField.mul_mem_piece`: the product of elements of the pieces of
  depths `r` and `s` lies in the piece of depth `r + s`, since the valuation is
  additive.
- `GradedField.reduce_congr`: equal elements at equal depths have equal
  reductions. This moves between pieces whose depths are equal but not
  definitionally equal.
- `TameGrading.lt_val_of_untame`: at a depth `r` with `p ∣ r.den`, every
  element of the piece of depth `r` has valuation strictly larger than `r`.
  This is `TameGrading.reduce_of_untame` combined with the kernel description
  `GradedField.ker_reduce`.
- `TameGrading.reduce_mul`: the reduction is multiplicative at all rational
  depths, `reduce (r + s) (x y) = reduce r x · reduce s y`. If `p` divides
  `r.den` or `s.den`, both sides vanish: the right side by
  `reduce_of_untame`, and the left side because `x y` then has valuation
  strictly larger than `r + s`. Otherwise the depth `r + s` is also tame, and
  `TameGrading.reduce_eq` identifies each reduction with the residue of
  `x / ϖ^r`, `y / ϖ^s` and `x y / ϖ^(r+s)`. Then `power_add` and the
  multiplicativity of the residue map give the equality.
- `TameOperator.exists_realizedBy`: every `τ : TameOperator k` is realized by
  some `g ∈ Gal(Ω/F)`. `tameOperatorStatement` (module
  `TameOperatorProof`) shows that `T` is normal over `F` and gives
  `σ ∈ Gal(T/F)` realizing `τ`. Restriction `AlgEquiv.restrictNormalHom` from
  `Gal(Ω/F)` to `Gal(T/F)` is surjective, and a preimage `g` of `σ` satisfies
  `g z = σ z` for `z ∈ T`.

## The Galois action in split coordinates

`Chart.smul_expand`. Let `g ∈ Gal(Ω/F)` realize `τ`, and let scalars `c a`
satisfy `g • C.root a = c a • C.root (t.index τ a)`. Then for every toral
point `Y` over `Ω` and all root coefficients `z`,
$$
  g \cdot \texttt{C.expand}(Y, z) =
  \texttt{C.expand}\bigl(\texttt{changePoint}\,(\texttt{t.weight}\,\tau)\,
    (\texttt{galoisValues}\,g)\,Y,\;
    b \mapsto g(z(e^{-1}b))\,c(e^{-1}b)\bigr),
  \qquad e = \texttt{t.index}\,\tau .
$$
The proof splits `C.expand (Y, z)` as `C.expand (Y, 0) + C.expand (0, z)`.
The Galois action on the geometric Lie algebra is `lieKernelMapLinear C.G g`,
which is additive. On the toral summand the field `tangent` of `C.Realizes t`
applies. On the root summand `C.roots` writes the vector as `∑ z a • C.root a`.
The action is semilinear (`map_smulₛₗ`), so each term becomes
`g (z a) • (c a • C.root (e a))`. Reindexing the sum by `e` (`Equiv.sum_comp`)
gives the right side.

## Descent equations for the coordinates

`Chart.Coordinates.coords_galois`. Let `σ ∈ Gal(T/F)` realize `τ`, let
`g ∈ Gal(Ω/F)` restrict to `σ`, and let `X` be a rational Lie vector with
coordinates `(Y, z) = f.coords X`. Then

- `Y (t.weight τ χ) = σ (Y χ)` for every character `χ`;
- there are `c a` in the piece of depth `t.shift τ a`, with reduction
  `t.residue τ a`, such that `z (t.index τ a) = σ (z a) · c a` for every root
  `a`.

The scalars `c a` are those of the field `multiplier` of `C.Realizes t`. By
`f.spec`, `C.expand` of the coordinates is the extension of `X` to the
geometric Lie algebra, and this extension is fixed by `g` because `X` is
rational. With `Chart.smul_expand`, the vector `C.expand` of the coordinates
is therefore also `C.expand` of the transformed coordinates. Since `C.expand`
is a linear equivalence, the two pairs of coordinates agree. Reading the toral
component at `t.weight τ χ` and the root component at `t.index τ a`, and using
`g z = σ z` on `T`, gives the two families of equations.

## The four conditions

`Chart.Coordinates.leading_mem_grade` proves that `f.leading v d X` lies in
`t.grade v d` for every `X` in `f.lattice v d`.

- Conditions 1 and 2: `TameGrading.reduce_of_untame` gives the vanishing of
  every reduction at an untame depth.
- Condition 3: `TameOperator.exists_realizedBy` gives `g` and `σ` realizing
  `τ`. By `coords_galois`, the toral coordinate at `t.weight τ χ` is the
  image `TameGrading.onPiece σ d` of the coordinate at `χ`.
  `TameGrading.reduce_onPiece`, applied to `tameEquivariance` (module
  `TameEquivarianceProof`), turns the reduction of this image into
  `τ.onGrade d` of the reduction.
- Condition 4: with `g`, `σ` and `c` as before, `coords_galois` gives
  `z (t.index τ a) = σ (z a) · c a`. The hypothesis `t.Position v` gives
  `rootDepth v d (t.index τ a) = rootDepth v d a + t.shift τ a`, so
  `GradedField.reduce_congr` rewrites the reduction at `t.index τ a` as the
  reduction of the product at depth `rootDepth v d a + t.shift τ a`.
  `TameGrading.reduce_mul` splits it into the reduction of `σ (z a)`, which is
  `τ.onGrade (rootDepth v d a)` of the reduction of `z a` by `reduce_onPiece`,
  times the reduction of `c a`, which is `t.residue τ a`.

`Facet.fixedGrade` applies `leading_mem_grade` to each element of the range
of `f.leading v d`.

## Origin

The statement is the inclusion of the reduction of the rational lattice in the
fixed vectors in the formulation in [`FacetDescent`](FacetDescent.md) of
Waldspurger, `waldspurger-endoscopie-changement-caracteristique-preprint`,
§2.3, Lemma 2.3.2. The proof here is the standard Galois-descent argument: a
rational vector is fixed by the absolute Galois group. The Galois group acts
on split coordinates through the transport data. Its effect on the leading
terms is the tame action on the graded pieces. The untame depths contribute
only zero reductions.
