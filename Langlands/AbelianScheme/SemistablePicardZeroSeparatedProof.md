# Separatedness of the semistable Picard identity subfunctor

`semistablePicardZeroSeparated` proves `SemistablePicardZeroSeparatedStatement`.
Let `V` be a discrete valuation ring and `f : X ⟶ Spec V` a semistable curve.
Let `A` be an open subfunctor of the relative Picard functor satisfying
`IsPicardFibreIdentity`: for every field `K`, every `t : Spec K ⟶ Spec V` and
every smooth scheme `Q` over `K` representing the restricted Picard functor, a
morphism `v : W ⟶ Q` of schemes over `K` corresponds to a point of `A` exactly
when the image of `v` lies in the connected component of `Q` through the
rational point corresponding to the unit.
Then the diagonal of `A` is representable by closed immersions.

The field-valued membership condition identifies `A` with the open fibrewise
identity subgroup of the smooth Picard algebraic space. This comparison gives
its pointwise subgroups and an étale surjective atlas with smooth scheme
source, locally of finite type over `Spec V`.

The represented diagonal pulled back to the product of two copies of that atlas
is a monomorphic scheme equalizer of two Picard classes. Since `V` is
noetherian, the product is locally of finite type over a noetherian base and
hence locally noetherian. The two classes lie in `A`, so their quotient lies in
`A` as well, and the closed triviality locus argument applies fppf locally to
that quotient. It makes the equalizer a closed immersion. Closedness then
descends along the étale surjective product atlas.

The separatedness assertion is part of Bosch, Lütkebohmert and Raynaud,
*Néron Models* (1990), `bosch-lutkebohmert-raynaud-1990-neron-models`, §9.4,
Theorem 1 (printed p. 259, PDF p. 266). The proof in the source (printed
p. 262, PDF p. 269) obtains it from étale-local representability by a scheme,
§9.3, Theorem 7, and a canonical ample line bundle. The argument implemented
here is different: the fibre section criterion from componentwise degree zero,
the unit seesaw theorem for the closed triviality locus, and fppf descent of
closed immersions along the product atlas give the closed diagonal.
