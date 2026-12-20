# Levi separation from central translates

This module reduces `LeviSeparationStatement` (in
[SourceRestriction](SourceRestriction.md)) to a purely algebraic statement
about central translates of Levi-regular points, and proves the reduction.
The setting is that of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.3.1 pp. 55–57 and I.4.11
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

## The algebraic statement

`LeviCentralRegularStatement` concerns a nonarchimedean local field `F` of
characteristic zero, [LeviCoordinates](LeviCoordinates.md) `L` for a twisted
Levi `M` (twist `β`) of `G` (twist `α`), and a connected reductive `M`. For
every point `p : Regular β`, it asks that

```
∃ᶠ a in 𝓝 1,  a ∈ (center M)(F)  ∧  Nonempty (RegularModel α (L.chart.j (a * p))).
```

So every neighbourhood of `1` in `M(F)` contains a rational point `a` of the
scheme-theoretic centre of `M` such that the image `j(a p)` of the translate
in the ambient chart is strongly regular for `α`: it is twisted semisimple,
and its full twisted centralizer has a smooth affine commutative model whose
identity component is a torus.

Mathematical origin. Write `γ = p·zθ` for the element of the twisted Levi
space. Then `j(a p)` corresponds to `aγ`. Let `A_M̃` be the maximal split
torus in the centre of `M` on which `γ` acts trivially. By MW I.3.1 (10),
p. 56, a twisted Levi space is the centralizer of its split central torus,
`M̃ = Z_G̃(A_M̃)`; in particular `M = Z_G(A_M̃)`. The structure
`LeviCoordinates` provides the twisted Levi space: the point `z` and `α`
normalize both the Levi and the unipotent radical (fields `twist` and
`square`). For `a ∈ A_M̃(F)`, the element `aγ` is semisimple and
`M_{aγ} = M_γ`. A nonzero weight `λ` of `A_M̃` on the Lie algebra of `G`
gives a fixed vector of `Ad(aγ)` only if `λ(a)⁻¹` is an eigenvalue of `Ad(γ)`
on the `λ`-weight space. An element of `G_{aγ}` outside `M` gives a Weyl
element that moves `A_M̃`. Each of these conditions cuts out a proper Zariski
closed subset of `A_M̃`. Outside these finitely many subsets, `G_{aγ} = M_γ`.
Therefore `aγ` is strongly regular whenever `γ` is strongly regular in `M̃`.
Every neighbourhood of `1` in the split torus `A_M̃(F)` is Zariski dense,
which gives the frequently-near-`1` formulation. The module states this
assertion and does not prove it.

The statement asks only for central points of `M`, not for points of
`A_M̃`, so the proof may use any convenient central subgroup.

## The reduction

`leviSeparation_of_leviCentralRegular` proves `LeviSeparationStatement` from
`LeviCentralRegularStatement`. Let `f` be a Schwartz–Bruhat function on
`M(F)` whose normalized orbital integrals vanish at all points of
`L.regular`, and let `p : Regular β`. The kernel of the source tests is the
intersection of the kernels of the normalized orbital forms, so it suffices
to show `D.normalized h p f = 0`.

1. `eventually_forall_mul_eq`: a locally constant compactly supported
   function `f` on a topological group satisfies `f (a * y) = f y` for all
   `y` and all `a` near `1`. By the tube lemma
   (`IsCompact.eventually_forall_of_forall_eventually`), this holds for `y`
   in the compact support for `a` near `1`. Applying the same to `a⁻¹`
   handles points `y` with `a * y` in the support. Elsewhere both values
   are zero.
2. Combining this with the algebraic statement
   (`Filter.Frequently.and_eventually`) gives a central `a` such that
   `f (a * y) = f y` for every `y` and `j(a p)` is ambient-regular.
3. `innerIso_hom_eq_id_of_mem_center`: conjugation by a central point is the
   identity, so `adjointAt_mul_of_mem_center` gives
   `adjointAt β (a * p) = adjointAt β p`. Every field of `RegularModel`
   depends on the point only through this automorphism
   (`RegularModel.ofAdjointAt`). Hence `a * p` is Levi-regular, and with `j(a p)`
   ambient-regular it defines a point `q` of `L.regular`. Thus
   `D.normalized h q f = 0` by hypothesis.
4. The square-root discriminants at `a * p` and `p` agree, as both are
   defined from the differential of the same automorphism. If this factor is
   zero, the claim is immediate. Otherwise the orbital integral at `a * p`
   vanishes.
5. `neutralPoints_eq_of_isRepresentedBy`: the models chosen at `q` and `p`
   represent the same subgroup functor, the fixed points of
   `adjointAt β p`. By `SubgroupFunctor.IsRepresentedBy.identityComponentIso_hom_comp`
   their identity components have the same rational image, so the neutral
   subgroups `H` at `q` and `p` coincide.
6. `rationalTwist_conj_mul`: twisted conjugation in the rational chart is
   `x⁻¹ y θ(x)`, so `conj x (a p) = a · conj x p` for central `a`. By step 1,
   the weighted orbit functions of `f` at `a * p` and at `p` agree on `H\M(F)`.
7. `orbital_eq_zero_of_eq`: on the same closed subgroup, two orbit measures
   for the same Haar measure differ only by a scalar. The subgroup Haar measures
   differ by a positive scalar `c`
   (`exists_eq_smul_of_isMulRightInvariant`), and then the compatible
   quotient measures satisfy `c • ν' = ν` (`IsCompatible.smul_eq_smul`).
   Hence the integral at `p` is `c` times that at `a * p`, which is zero.

The neutral Haar measures chosen at `p` and at `a * p` need not be related.
The vanishing test is insensitive to this choice, since the integrals at the
two points are proportional. No density of the ambient-regular locus or
general local constancy of orbital integrals is used. Central translation
leaves the centralizer, the discriminant and the orbit measure unchanged.
It changes the test function only by a translation, and `f` is invariant
under small translations.
