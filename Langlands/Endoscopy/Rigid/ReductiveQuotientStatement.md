# The quotient `Ḡ = G/Z` of an object of `𝓡` in characteristic zero

The module `Langlands.Endoscopy.Rigid.ReductiveQuotientStatement` states
`Langlands.Endoscopy.Rigid.ReductiveQuotientStatement`. This file states the theorem and does
not prove it.

## Statement

Let `F` and `K` be fields with `[CharZero F]`, `[Algebra F K]` and `[IsSepClosure F K]`, and let
`X : ReductiveObject F` satisfy `X.IsValid K` (module `Langlands.Endoscopy.Rigid.Abelianized`).
Then

- `GroupScheme.RelativeRoot.IsFppfQuotient (GroupScheme.SubgroupFunctor.range X.z) X.q`: the
  underlying morphism of schemes of `q : G → Ḡ` is flat, surjective and locally of finite
  presentation, and the range of the inclusion `GroupScheme.kernelι X.q` of the
  scheme-theoretic kernel of `q` equals the range of `z : Z → G`, as subgroup functors of `G`
  (that is, on `T`-points for every scheme `T` over `Spec F`);
- `GroupScheme.IsCentralIsogeny X.q`: `q` is finite, flat, surjective and locally of finite
  presentation, with central kernel.

Both conclusions concern the given morphism `X.q`, not some quotient of `G` by `Z` that is
isomorphic to `Ḡ` on points.

## Source

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(`kaletha-rigid-inner-forms-2016`, PDF SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`; PDF page = printed
page − 557). In §3.2 (printed p. 573) the category `𝒜` consists of embeddings `Z → G` of a
finite group `Z` into the centre of an affine algebraic group `G` over `F`, and `𝓡 ⊂ 𝒜` is the
full subcategory where `G` is connected reductive. In §5.1 (printed p. 590), for `G` connected
reductive and `Z` a finite central subgroup, Kaletha sets `Ḡ = G/Z` and uses the natural
projection `G → Ḡ`. The statement says that the data `ReductiveObject` with `IsValid` give
exactly this quotient: `Ḡ` is the fppf quotient `G/Z` and `G → Ḡ` is a central isogeny, as
for any quotient of a connected reductive group by a finite central subgroup.

## Why the hypotheses are stated this way

`ReductiveObject.IsValid` describes `q` through `K`-points only: `q` is surjective on
`K`-points, and `g ∈ G(K)` lies in the kernel of `q` on `K`-points exactly when it comes from
`Z(K)`. Over a field of characteristic zero these point conditions determine the
scheme-theoretic kernel and the flatness of `q`: by Cartier's theorem the group schemes `Z`
and `ker q` are reduced, so two subgroups are compared by their points over the algebraically
closed field `K` (a separable closure of a perfect field is algebraically closed).

In characteristic `p > 0` the statement is false. Take `G = Ḡ = 𝔾_m`, `q` the identity and
`z : μ_p → 𝔾_m` the inclusion. Since `μ_p(K) = 1`, the point conditions of `IsValid` hold,
and the identity is a central isogeny. But the scheme-theoretic kernel of `q` is trivial,
whereas `μ_p` is not: over `K[ε]/(ε²)` the point `1 + ε` satisfies `(1 + ε)^p = 1 + pε = 1`,
so it lies in the range of `z` and not in the range of the kernel inclusion of `q`. Hence
`range (kernelι q) = range z` fails, and `CharZero F` is needed for the first conclusion.

The statement adds no hypothesis on smoothness of the kernel, exactness, flatness,
isogeny or properness beyond `X.IsValid K`.
