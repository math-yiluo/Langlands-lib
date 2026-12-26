# Rational invariant pairings with prescribed toral values

Let \(G\) be a group over a field \(F\), affine and locally of finite type, with a Galois
pinning \(d\) (`GaloisPinningData F K G`) over an extension \(K\): a torus over \(F\) whose base
change is a split maximal torus of the connected reductive group \(G_K\), with character lattice
\(X\). Geometric toral points are the \(\mathbb Z\)-linear maps \(U : X\to K\)
(`ToralPoint (pinningDatum d) K`); `DiagramLieCoverTorus.vec d U` is the corresponding vector of
\(\mathrm{Lie}(G)(K)\). The Galois action on toral points is
`IdentifiedCentralizersProof.galPoint d σ U` \(=\sigma\circ U\circ e_\sigma^{-1}\), with \(e_\sigma\) the action of
`d.galoisAction σ` on \(X\).

The main result, `exists_pairing`, turns a form on toral points into an invariant pairing on
the rational Lie algebra `Space G` (the structure `Pairing G`: symmetric, nondegenerate,
invariant under the rational points of \(G\)).

## Toral vectors

- `IdentifiedCentralizersProof.exists_point` in
  [IdentifiedCentralizersProof](../Nonstandard/IdentifiedCentralizersProof.md) gives every
  tangent vector \(t\) of the split torus a toral point \(U\) such that
  `coord t χ = U χ` for all characters \(\chi\).
- `exists_toralVector`: every vector of the zero weight space of \(\mathrm{Lie}(G_K)(K)\) for
  the split torus is a toral vector `Ngo.toralVector d.toSplitPinning t` (the zero weight space
  lies in the tangent space of the torus).
- `galoisEquiv_toralVector`: the Galois action on \(\mathrm{Lie}(G_K)(K)\)
  (`Lie.baseChangeGaloisEquiv F K G σ`) moves toral vectors by the twisted action on tangent
  vectors of the torus (`galoisTwist`).

## Galois equivariance

`form_galois`: let \(K\) have characteristic zero, let \(p\) be a form on toral points with
\(p(\sigma\cdot U,\sigma\cdot V)=\sigma(p(U,V))\), and let \(B\) be a symmetric form on
\(\mathrm{Lie}(G_K)(K)\) with \(B([z,x],y)+B(x,[z,y])=0\) whose values on toral vectors with
coordinates \(U,V\) are \(p(U,V)\). Then \(B(\tau x,\tau y)=\sigma(B(x,y))\), where \(\tau\) is
the Galois action of \(\sigma\). Proof: \(D(x,y)=\sigma^{-1}B(\tau x,\tau y)-B(x,y)\) is
\(K\)-bilinear (\(\tau\) is \(\sigma\)-semilinear), symmetric, and bracket-invariant (\(\tau\)
preserves brackets, `Lie.baseChangeGaloisEquiv_lie`). On the zero weight space its arguments
are toral vectors; \(\tau\) moves them to toral vectors whose coordinates are the Galois
translates of the coordinates (`coord_galoisTwist_point`), so \(D\) vanishes there by the
equivariance of \(p\). Hence \(D=0\) by `InvariantFormRoots.eq_zero_of_toral`.

## Rational vectors

`extend v` is the image of a rational vector \(v\) in \(\mathrm{Lie}(G_K)(K)\) (through
`lieKernelMapLinear G (Algebra.ofId F K)` and `Lie.kernelBaseChangeLinearEquiv`). It is
additive and semilinear (`extend_add`, `extend_smul`), injective (`extend_injective`, from
`Lie.lieKernelMapLinear_base_injective`), and compatible with the action of rational points
(`symm_adjoint`, `extend_smul_point`, from `adjoint_naturality` and
`Lie.kernelBaseChangeLinearEquiv_adjoint`).

## Descent

`exists_pairing`: let \(F\) and \(K\) have characteristic zero with \(K\) an algebraic closure
of \(F\), and let \(p\) be a symmetric nondegenerate form on toral points, invariant under the
Weyl group (\(p(U\circ w,V\circ w)=p(U,V)\)) and Galois equivariant. Then there is a pairing
\(P\) on `Space G` such that whenever one geometric point \(g\) of \(G\) conjugates the images
of rational vectors \(v,w\) to `vec d U` and `vec d V`, the image of \(P(v,w)\) in \(K\) is
\(p(U,V)\).

Proof:

1. Transport \(p\) along `addMonoidHomLequivInt` to additive maps \(X\to K\) and apply
   `InvariantFormExtension.exists_invariantForm` to the split group \(G_K\): this gives a
   symmetric nondegenerate form \(B\) on \(\mathrm{Lie}(G_K)(K)\), invariant under
   \(\mathrm{Ad}(G_K(K))\) and the bracket, with toral values \(p\).
2. By `form_galois` and since the Galois action fixes `extend v`
   (`Lie.lieKernelMapLinear_base_fixed`), \(B(\mathrm{extend}\,v,\mathrm{extend}\,w)\) is fixed
   by \(\mathrm{Gal}(K/F)\). The extension \(K/F\) is Galois (`IsAlgClosure.isGalois`), so the
   value lies in \(F\) (`InfiniteGalois.mem_range_algebraMap_iff_fixed`); \(P(v,w)\) is its
   preimage, bilinear because `algebraMap F K` is injective.
3. \(P\) is symmetric because \(B\) is. If \(P(v,\cdot)=0\), the functional
   \(B(\mathrm{extend}\,v,\cdot)\) vanishes on the images of rational vectors, which span
   \(\mathrm{Lie}(G)(K)\) over \(K\) (`Lie.mem_span_range_lieKernelMapLinear`); so
   \(\mathrm{extend}\,v=0\) by nondegeneracy of \(B\) and \(v=0\).
4. Invariance under rational points follows from `extend_smul_point` and the
   \(\mathrm{Ad}\)-invariance of \(B\).
5. Toral values: moving both vectors by \(g\) does not change \(B\), and turns them into the
   toral vectors of the tangent vectors `DiagramLieCoverTorus.tangent d U` and `… V`, whose
   coordinates are \(U\) and \(V\) (`DiagramLieCoverTorus.coord_tangent`).

## Origin

This is the standard descent of an invariant form from a splitting field: an invariant form on
the split Lie algebra whose restriction to the Cartan subalgebra of a torus defined over \(F\)
is Galois equivariant is itself Galois equivariant, hence takes rational values on rational
vectors (Galois descent for a Galois extension of fields).
