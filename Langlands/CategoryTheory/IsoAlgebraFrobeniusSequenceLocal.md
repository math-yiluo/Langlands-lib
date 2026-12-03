# Reflection of the Frobenius sequence

The Frobenius property of an object \(N\) for \(L \dashv R\) and a structure
\(e \colon T \circ L \cong L\) is the exactness of
\[
0 \longrightarrow N \xrightarrow{\eta_N} RLN
  \xrightarrow{\psi_N-1} RLN \longrightarrow 0
\]
together with \(R\)-acyclicity of \(LN\). The isomorphism \(e\) uses an endofunctor equivalence
\(T\). The comparison with the unit of the invariants adjunction is
`unitIsoLocus_ofCompIsoAdjunction_iff` in
[IsoAlgebraFrobeniusSequenceTransfer](IsoAlgebraFrobeniusSequenceTransfer.md).

## Base change and the automorphisms

Consider a second datum \(L' \dashv R'\), \(e' \colon T' \circ L' \cong L'\) and functors
\(I \colon C \to C'\), \(J \colon D \to D'\), where \(L \colon C \to D\) and
\(L' \colon C' \to D'\). The input is a comparison \(\zeta \colon L'I \cong JL\) compatible
with \(e\), \(e'\) and an exchange isomorphism \(T'J \cong JT\).
`baseChangeLift` applies the base-change construction to the lifted adjunctions of
[IsoAlgebraFrobeniusSequenceLift](IsoAlgebraFrobeniusSequenceLift.md).
The result is a morphism of objects with automorphisms from \(IRLN\) to \(R'L'IN\).
Its underlying morphism is the \(L \dashv R\), \(L' \dashv R'\) mate of \(\zeta\)
at \(LN\), followed by \(R'(\zeta_N^{-1})\) (`baseChangeLift_hom_f`).

`unit_baseChangeLift` uses the unit identity for mates and cancels the comparison with its
inverse. `frobAut_baseChangeLift` uses that the morphism commutes with the automorphisms of
the identity functor algebras. The structure maps on the two lifts of the trivial
automorphism at \(N\) and its image at \(IN\) are \(e_N\) and \(e'_{IN}\), respectively.

## Reflection in abelian categories

- `frobeniusSequence_map_exact` compares the image of the Frobenius complex under an exact
  functor \(\Phi \colon C \to C'\) with the Frobenius complex of \(\Phi N\). An isomorphism
  \(\Phi RLN \cong R'L'\Phi N\) respecting the unit and automorphism gives an isomorphism
  of these short complexes. If \(\Phi N\) has the Frobenius property, the image complex is
  exact, its first map is monic, and its second map is epic.
- `frobeniusSequence_of_forall_map` uses a family of additive exact functors \(\Phi_i\)
  jointly reflecting zero objects. It uses their preservation of kernels, cokernels,
  and homology to reflect the monomorphism, epimorphism, and exactness of the Frobenius
  sequence. It combines those conclusions with the assumed acyclicity of \(LN\).
- `rightAcyclic_of_forall_map` reflects acyclicity for additive left exact \(R\) given
  additive left exact \(R'_i\), additive right exact \(\Phi_i\) jointly reflecting zero
  objects, and additive exact \(\Psi_i\) with \(\Phi_i R \cong R'_i \Psi_i\).
  The source categories of \(R\) and \(R'_i\) have injective resolutions. Each \(\Psi_i\)
  sends injectives to \(R'_i\)-acyclic objects. Given \(Y\) with all \(\Psi_iY\) acyclic,
  embed it into an injective \(B\) with cokernel \(Q\). Applying \(R'_i\Psi_i\) to
  \(B \to Q\) yields an epimorphism, so \(RB \to RQ\) is epic by reflection of cokernels.
  The long exact sequence gives the vanishing of \(R^1 R(Y)\). Each \(\Psi_i Q\) is
  acyclic by the long exact sequence for \(R'_i\). Dimension shifting gives the higher
  vanishing by induction for all such \(Y\).

`CategoryTheory.ObjectProperty.prop_biproduct_of_extensions` records the finite sum
consequence of extension closure. For a property containing zero and closed under
isomorphisms, the split short exact sequence for a binary biproduct shows closure
under binary products. Mathlib's `IsClosedUnderFiniteProducts.mk'` gives closure
under finite products, and the biproduct is isomorphic to the product.

The comparison and reflection results follow from these categorical constructions.
They apply to the geometric-fibre base-change square in
[CondensedFrobeniusSequenceLocal](../Correspondence/Laumon/CondensedFrobeniusSequenceLocal.md).
