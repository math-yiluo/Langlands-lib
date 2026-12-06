# Isomorphisms detected on rational points

`isoOfBijectiveRationalPoints` equips a separated finite-type morphism of
integral schemes over an algebraically closed field of characteristic zero
with an inverse when the target is locally of finite type over the field and
has normal stalks, and the morphism is bijective on rational points.

The first step, `universallyInjective_of_injective_rationalPoints`, applies to
a separated morphism locally of finite type whose target is locally of finite
type over the field; this makes the fiber product below locally of finite type
over the field. The finiteness hypothesis on the target cannot be dropped:
over a non-Jacobson base such as a formal disk, injectivity on rational points
says little about the generic point.

The diagonal of a separated morphism is a closed immersion. A rational point
of its target corresponds to a pair of rational points of the source with the
same image. Injectivity makes the two points equal, so every rational point of
the fiber product factors through the diagonal. Closed points are rational and
dense in the fiber product by the Jacobson property. The diagonal is therefore
surjective, proving universal injectivity by the equivalence in the Stacks
Project, Tag 01S4, formalized as `tfae_universallyInjective`.

Surjectivity on rational points gives dominance and injectivity gives local
quasi-finiteness by `locallyQuasiFinite_of_injective_rationalPoints`. Universal
injectivity makes the extension of generic residue fields purely inseparable.
It is also separable in characteristic zero, so the residue field map is
surjective. The generic stalk of the integral source is a field, which lets
Lean lift this surjectivity to the generic stalk map. The open immersion
consequence of Zariski's Main Theorem in
`HenselianBirationalSolution.BirationalZMT` then applies. The open image contains
every closed point, so its closed complement is empty.
