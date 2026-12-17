# Scalar extension of the principal triple

`Langlands.Ngo.principalBaseChange` proves
[`PrincipalBaseChangeStatement`](PrincipalTransport.md). Let \(K/k\)
be a field extension and let \(q\) be any `SplitPinning.BaseChange` of the
split pinning \(p\). Write \(\mathfrak g\) and \(\mathfrak g_K\) for the Lie
algebras of the two group schemes. The comparison is
\[
  D : K\otimes_k\mathfrak g \simeq \mathfrak g_K,
  \qquad L(x)=D(1\otimes x).
\]
Here \(D\) is `Lie.schemeScalarExtension` and \(L\) is `p.lieBaseChange K`.
The proof treats the torus isomorphism and root correspondence supplied by
\(q\) explicitly. In particular it allows transcendental extensions.

## Heights, brackets and the pinned sum

Take an integral expansion of a root over \(k\) in the simple roots. Pull
its coefficients back along `q.indexEquiv`. The resulting combination of
simple roots over \(K\) equals the corresponding root. Indeed, the character
lattice isomorphism of `q.torusIso` sends the two sides to the base changes
of the original combination and root by `q.root_eq` and `q.simple_iff`.
`RootPairing.Base.height_eq_sum` then computes both heights as the sum of
the same coefficients. Taking the finite supremum in `coxeterBound` gives
equal bounds, including zero for the empty root system. The equality of
field characteristics gives the equivalence of `GoodCharacteristic`.

The two factors of \(D\) lift to Lie equivalences. The first is
`Lie.kernelScalarExtensionLieEquiv` and the second is the inverse of
`Lie.kernelBaseChangeLieEquiv`. Since the bracket of \(1\otimes x\) and
\(1\otimes y\) is \(1\otimes[x,y]\), \(L\) preserves brackets. Additivity
and reindexing along `q.simpleEquiv` carry the sum \(e\) of the pinned
simple-root vectors to the new sum \(e_K\), by `q.rootVector_eq`.

## The centralizer and the height spaces

For any subspace \(U\subseteq\mathfrak g\), the \(K\)-span of \(L(U)\)
is the image under \(D\) of `U.baseChange K`. The proof uses this description
in two ways.

* For the centralizer take \(U=\ker(\operatorname{ad} e)\). On the vectors
  \(1\otimes x\), bracket compatibility gives the intertwining of the
  extended operator with \(\operatorname{ad} e_K\) by \(D\). Linearity and
  tensor induction give it on all tensors. Flatness of \(K\) over \(k\)
  identifies the base change of the kernel with the kernel of the extended
  operator by `Module.Flat.ker_lTensor_eq`. Its image is therefore exactly
  \(\ker(\operatorname{ad} e_K)\).
* For the height spaces, `weightSpace_baseChange_mem` transports each
  adjoint weight vector. The torus inclusion equation of \(q\) and
  `weightSpace_comapIso` identify the resulting weight with the one for
  the new pinning. In degree zero `principalGrade_zero_eq_weightSpace`
  identifies the entire toral Lie algebra with the zero weight space.
  In each nonzero degree, height preservation and induction on sums of
  root spaces give the corresponding inclusion. To see equality, the
  original grades form an internal direct sum by `iSupIndep_principalGrade`
  and `iSup_principalGrade`. After tensoring, they still form an internal
  direct sum by `DirectSum.IsInternal.baseChange`, so their images under
  \(D\) span \(\mathfrak g_K\). The target grades are independent. Thus each
  inclusion is equality by `iSupIndep.le_iff_eq_of_iSup_eq_top`.

## The other two entries

`IsPrincipalTriple.baseChange` transports any solution of the triple
conditions in every characteristic. The degree-zero inclusion transports
toral membership. For derived membership, `derivedSubgroup_baseChange_eq_of_field`
identifies the subgroup functors. Under `SubgroupFunctor.mem_lie_baseChange_iff`
the tangent membership reduces to extension of the coefficients of an
original tangent vector, which is `SubgroupFunctor.lie_map_mem`. The three
bracket equations now follow from bracket preservation, additivity and
transport of the pinned sum. If the target root index type is empty, so
is the original one by the root bijection. The lowering element then
remains zero, even in characteristic two.

Only the final identification uses `GoodCharacteristic`. Over \(k\),
[`principalTriple`](PrincipalTripleProof.md) shows that `principalH p`
and `principalMinus p` complete the pinned sum to a triple. Transport
gives a triple over \(K\), where the same bound holds. Applying
`principalTriple` over \(K\) identifies the transported entries with
`principalH q.pinning` and `principalMinus q.pinning` by uniqueness.

## Source and scope

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.1 p. 8, §1.2 p. 9 and §1.3.3 p. 11 before (1.3.4),
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
Ngô defines the height and characteristic bound, gives uniqueness of the
triple for the pinned sum with toral derived first entry, and uses
invariance under pinning-preserving automorphisms. The field extension
and span identities are derived consequences of the split pinning data
and Lie algebra comparison. The argument uses the standing bound of
§1.1 for the distinguished pair and makes no assertion about the affine
slice in Lemma 1.2.1.
