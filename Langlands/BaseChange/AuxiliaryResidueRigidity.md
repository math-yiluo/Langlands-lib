# Rigidity of conjugation for matrices with a primitive residue

This module proves the congruence argument of the proof of Lemma 2 of
Henniart–Herb, *Automorphic induction for GL(n)* (stated in Appendix A.2,
printed p. 187, and proved in A.5, printed p. 189). Lemma 2 asserts that a
conjugator taking an element of their support set into that set lies in the
inducing group. For the set `ζ U_{E'} K_a` printed in A.2 that assertion
fails when `N ≥ 2`, because a Frobenius automorphism of `E'` conjugates `ζ`
into the same set (see `Langlands.BaseChange.AuxiliaryMatchingAssembly`).
Here the argument is stated for matrices over an abstract integral domain
with the residue conditions `IsRigidResidue` made explicit. Its base step
treats congruences `x ≡ u ζ` with `u` a unit of the base ring, which is the
case of the scalar-congruence window used in this construction
(`Langlands.BaseChange.AuxiliaryLocalRigidity`). It applies over any
nonarchimedean local field. The proof is internal and follows the source's
argument, with one change in the level-raising step described below.

## Setting

`ResidueData r ϖ` collects the hypotheses on an integral domain `O`, an
element `ϖ ∈ O` and a ring homomorphism `r : O → k` to a field: `ϖ ≠ 0`;
`r` is surjective; `r a = 0` exactly when `ϖ ∣ a`; and every element with
nonzero residue is a unit. For the ring of integers of a nonarchimedean local
field, a uniformizer and the residue map satisfy these conditions.

`IsRigidResidue Z e M` collects the conditions on a matrix
`Z ∈ M_n(k)` (the reduction of `ζ`), for a finite index type `n`:

* `commute_of_commute_pow`: every matrix commuting with `Z^e` commutes with
  `Z`;
* `mem_of_commute`: every matrix commuting with `Z` is a polynomial in `Z`;
* `isUnit_of_ne_zero`: every nonzero polynomial in `Z` is invertible;
* `pow_eq_one`, `natCast_ne_zero`: `Z^M = 1` with `M` nonzero in `k`;
* `pow_exponent`: `w^e = 1` for every nonzero `w ∈ k`.

For `k` finite with `q` elements one takes `e = q - 1`. If `k[Z]` is a field
of `q^N` elements with `n` of size `N`, then the conditions with
`M = q^N - 1` express that the centralizer of `Z` is `k[Z]`, that `k[Z]` is a
field, and the form of primitivity used in the base step below: a matrix
conjugating `Z` to `w Z` with `w ∈ k^×` commutes with `Z^{q-1}`, hence with
`Z`. These conditions are the hypotheses chosen for this argument; the
source assumes only that the residue of `ζ` generates the residue field of
the unramified extension of degree `N`.

## Statements

* `eq_zero_of_smul_one_eq_zero`: a scalar matrix of positive size vanishes
  only for the zero scalar.
* `eq_zero_of_commutator`: if `X Z - Z X = s Z` and `Z^M = 1` with `M` nonzero
  in `k`, then `s = 0`. Indeed `X Z^j = Z^j X + (j s) Z^j` for all `j`, and
  `j = M` gives `M s = 0`.
* `map_aeval`: reduction commutes with evaluation of polynomials at matrices.
* `map_smul_pow_eq_zero`, `exists_eq_smul_of_map_eq_zero`: a matrix has zero
  reduction exactly when it is `ϖ` times a matrix over `O`.
* `isUnit_of_isUnit_map`: a matrix over `O` with invertible reduction is
  invertible, by the determinant.
* `smul_left_cancel`: cancellation of `ϖ^b` in `M_n(O)`.
* `commute_aeval_self`: a polynomial in `ζ` commutes with `ζ`.
* `rigidity_base`: suppose `x ≡ u ζ` and `y ≡ u' ζ` modulo `ϖ` with units
  `u, u'`, `g x = y g`, and the reduction `ḡ` of `g` is nonzero. Then `ḡ` is
  invertible, `g ≡ R(ζ)` modulo `ϖ` for a polynomial `R` over `O`, and
  `r u = r u'`.
* `rigidity_step`: if moreover `x ≡ u ζ`, `y ≡ u' ζ` modulo `ϖ^a`,
  `g ≡ R(ζ)` modulo `ϖ^b` and `u' ≡ u` modulo `ϖ^b` with `1 ≤ b < a`, then
  both congruences hold modulo `ϖ^(b+1)`.
* `rigidity`: for `a ≥ 1`, under the hypotheses of `rigidity_base` with
  congruences modulo `ϖ^a`, the matrix `g` is invertible, `g ≡ R(ζ)` modulo
  `ϖ^a` for some polynomial `R`, and `u' ≡ u` modulo `ϖ^a`.

## Proof

Base step. Reducing `g x = y g` gives `ḡ Z = w Z ḡ` with
`w = r(u')/r(u)`, hence `ḡ Z^j = w^j Z^j ḡ` and, for `j = e`, `ḡ` commutes
with `Z^e`. So `ḡ` commutes with `Z`, is a polynomial in `Z`, and is
invertible since it is nonzero. Then `(1 - w) Z ḡ = 0` with `Z ḡ` invertible,
so `w = 1`. A lift of the polynomial gives `R`.

Inductive step. Put `c = R(ζ)`, invertible since its reduction is `ḡ`, and
write `c⁻¹ g = 1 + ϖ^b X` and `u' = u + ϖ^b t`. The conjugate
`y' = c⁻¹ y c` is still congruent to `u' ζ` modulo `ϖ^a`, because `c`
commutes with `ζ`. Expanding `(1 + ϖ^b X) x = y' (1 + ϖ^b X)` and cancelling
`ϖ^b` gives `X x - y' X = t ζ + ϖ^(a-b) D`. Modulo `ϖ` this reads
`X̄ Z - Z X̄ = (r t / r u) Z`. The source concludes by pairing with the
multiplication algebra under the trace form; here `eq_zero_of_commutator`
gives `r t = 0` directly. Hence `u' ≡ u` modulo `ϖ^(b+1)`, `X̄` commutes with
`Z`, and `X ≡ R₁(ζ)` modulo `ϖ`. Then
`g ≡ R(ζ) + ϖ^b R(ζ) R₁(ζ)` modulo `ϖ^(b+1)`.

The theorem `rigidity` combines the base step with induction on `b` from
`1` to `a`.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192, Appendix A.5,
printed p. 189. `henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
