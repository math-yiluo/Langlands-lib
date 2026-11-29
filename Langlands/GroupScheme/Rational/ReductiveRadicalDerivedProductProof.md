# Proof of generation and finite intersection

The theorem `reductiveRadicalDerivedProduct` proves
`ReductiveRadicalDerivedProductStatement`: for a connected reductive group
\(G\) over a field \(k\), its geometric solvable radical \(r : R\to G\) and a
derived subgroup \(d : D\to G\), the multiplication \(R\times_k D\to G\) is
surjective on underlying schemes and the pullback \(D\times_G R\) is finite
over \(k\). This is the generation and finite-intersection recall of David
Renard, *Représentations des groupes réductifs p-adiques*, V.2.1, printed
p. 104 (PDF p. 110), where it is recalled with a reference to the book's
reference [42] for proofs. The Lean proof combines results of the Library
on central tori, the radical and the centre, as follows.

## Surjectivity

The theorem `reductiveCentralTorusSurjectivity` gives a commutative group
scheme \(Z\) with a closed central torus inclusion \(z : Z\to G\) such that
the multiplication \(Z\times_k D\to G\) is surjective. A closed central torus
is smooth, connected, solvable and normal, so
`ReductiveGeometricSolvableRadical.range_le_of_isSolvableRadical`, applied to
the ground-field solvable radical contained in the hypothesis
`IsGeometricSolvableRadical r`, places the subgroup functor of \(z\) inside
that of \(r\). Since \(r\) is a closed immersion, hence a monomorphism,
`SubgroupFunctor.exists_factor_of_range_le` gives \(f : Z\to R\) with
\(f\) followed by \(r\) equal to \(z\).

By `subgroupProductMap_precomp_first`, composing \(f\times\mathrm{id}_D\)
with the multiplication \(R\times_k D\to G\) is the multiplication
\(Z\times_k D\to G\), which is surjective. Surjectivity of a composite gives
surjectivity of its second factor (`Surjective.of_comp`).

## Finite intersection

The theorem `reductiveRadicalCenter` shows that \(r\) is central, so the
subgroup functor of \(r\) lies in the centre functor `center G`. The theorem
`derivedCentralIntersectionFiniteness` gives a closed subgroup
\(c : C\to D\), finite over \(k\), whose subgroup functor is the inverse
image of `center G` under \(d\).

Let \(i : D\times_G R\to D\) be the first projection of
`subgroupIntersection d r`. It is a closed subgroup
(`isClosedSubgroup_subgroupIntersectionFst`), and its subgroup functor is the
inverse image under \(d\) of the subgroup functor of \(r\)
(`range_subgroupIntersectionFst`). Monotonicity of inverse images
(`SubgroupFunctor.comap_mono`) places it inside the subgroup functor of
\(c\), so `SubgroupFunctor.exists_factor_of_range_le` factors \(i\) as a map
\(D\times_G R\to C\) followed by \(c\). This factor is a closed immersion,
because its composite with \(c\) is the closed immersion \(i\)
(`IsClosedImmersion.of_comp`). The structure morphism of
\(D\times_G R\) is the factor followed by the structure morphism of \(C\);
a closed immersion is finite and \(C\) is finite over \(k\), so the composite
is finite.
