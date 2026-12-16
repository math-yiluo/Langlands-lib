# Proof of finiteness of actual Galois cocycles

`Langlands.LocalField.finiteGaloisCocyclesAndBound` proves
`FiniteGaloisCocyclesStatement`. The [statement](FiniteGaloisCocyclesStatement.md)
gives the comparison with Serre, *Galois Cohomology*, I §5.1 and III §§4.1–4.2,
and the application motivating finite nonabelian coefficients. The proof uses
no quotient by the action of coboundaries.

## Descending a pair

Let \(K/F\) be Galois and write \(\Gamma=\operatorname{Gal}(K/F)\).
For a homomorphism \(f:\Gamma\to G\) with open kernel,
`galoisFactorOfOpenKernel` takes \(E=K^{\ker f}\). An open subgroup is closed,
so infinite Galois correspondence identifies the subgroup fixing \(E\) with
\(\ker f\). Openness and normality make \(E/F\) finite and Galois. Its degree
is the index of the fixing subgroup, hence exactly the cardinality of the image
of \(f\). Restriction to \(E\) is surjective with this kernel, so
`MonoidHom.liftOfSurjective` produces the homomorphism on \(\operatorname{Gal}(E/F)\).

`galoisCocycleBound` applies this to
\[
  f(\sigma)=(c(\sigma),a(\sigma))\in W\rtimes\operatorname{Aut}(W).
\]
The action homomorphism for this semidirect product is the identity of
\(\operatorname{Aut}(W)\). Multiplicativity on the left coordinate is exactly
\(c(\sigma\tau)=c(\sigma)a(\sigma)(c(\tau))\). Both coordinates are trivial
on the intersection of the two given fixing subgroups. This intersection is
an open neighbourhood of the identity inside the kernel, so the kernel is
open. Its fixed field has degree at most \(|W|\,|\operatorname{Aut}(W)|\),
the size of the ambient semidirect product. Projecting the descended
homomorphism onto its right and left coordinates gives an action and a
cocycle on the finite Galois group. Projection of the factorization identity
recovers each original value.

## Counting the functions

Now \(F\) is a characteristic-zero nonarchimedean local field and \(K\) is
any algebraic closure of \(F\). `finiteGaloisFieldsOfBoundedDegree` transports
finite Galois intermediate fields along an \(F\)-isomorphism from \(K\) to
`AlgebraicClosure F`. Mapping subfields is injective and each subfield is
linearly equivalent over \(F\) to its image. Finiteness for a fixed degree
bound follows from [`finiteSubextensionsBoundedDegree`](FiniteSubextensionsBoundedDegreeProof.md).

For each such \(E\), the finite set of **all** functions
\(\operatorname{Gal}(E/F)\to W\) has finite image under precomposition with
restriction. `finiteGaloisCocycles` takes the union of these images over the
finitely many \(E\) of degree at most \(|W|\,|\operatorname{Aut}(W)|\).
The descent identity puts every required cocycle in that union. Thus
`finiteGaloisCocycles F K W a ha` gives a `Set.Finite` proof directly on the
functions, where `ha` witnesses triviality of the action on one finite
intermediate field's fixing subgroup. Any realized subset inherits finiteness
by `Set.Finite.subset`.

`exists_common_galois_cocycle_field` also chooses a finite Galois upper bound
for that finite family of intermediate fields, using closure under finite
composita. Its fixing subgroup lies in every pair's kernel, even as the
action varies for a fixed \(W\). The numerical bound above applies to the
individual fields. The common compositum may be larger.

## Continuity

For a discrete \(W\), continuity of each orbit map makes every point stabilizer
open. Since \(W\) is finite, their intersection is still open.
`exists_fixingSubgroup_action` uses the Krull neighbourhood basis to find a
finite intermediate field whose fixing subgroup lies in the intersection.
`exists_fixingSubgroup_cocycle` first cancels in the cocycle law at the identity
to get \(c(1)=1\), then applies the same basis argument to the open fibre of
\(1\). `finiteContinuousGaloisCocycles` uses these two witnesses and the
fixing-subgroup result. With a jointly continuous action `ha`, its orbit-map
hypothesis follows by `fun x => ha.comp (continuous_id.prodMk (continuous_const (y := x)))`.
