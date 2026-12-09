# The complexified Lie algebra of \(U(n-1,1)\)

`clozelNoncompactZero n` is the group \({}^0G\) of \(G=U(n-1,1)\) with
its real reductive structure `zeroReductive` (an `abbrev`; by
`clozelNoncompactUnitary_zeroGroup` this group is all of \(G\)).
The module identifies the complexification of its Lie algebra
\(\mathfrak g=\mathfrak u(n-1,1)\) with \(M_n(\mathbb C)\).

## The real form

Write \(\sigma\) = `ClozelRealPlace.noncompactInvolution n`.

- `noncompactInvolution_apply`: \(\sigma(X)=JX^{*}J\) with
  \(J\) = `signatureMatrix n (n - 1)` (definitional).
- `noncompactInvolution_smul`: \(\sigma(zX)=\bar z\,\sigma(X)\), so
  \(\sigma\) is conjugate-linear over \(\mathbb C\).
- `mem_clozelNoncompactZero_lieAlgebra`: the Lie algebra of \({}^0G\) is
  \(\{X\mid X+\sigma X=0\}\). It equals the Lie algebra of \(G\)
  (`RealReductiveGroup.zeroReductive_lieAlgebra_eq`), described by
  `mem_clozelNoncompactUnitary_lieAlgebra`.
- `noncompactInvolution_of_mem`: \(\sigma X=-X\) on \(\mathfrak g\).

## The isomorphism \(\mathbb C\otimes_{\mathbb R}\mathfrak g\cong M_n(\mathbb C)\)

Every \(Y\in M_n(\mathbb C)\) decomposes as \(Y=A+iB\) with
\(A=(Y-\sigma Y)/2\) and \(B=-i(Y+\sigma Y)/2\), both in \(\mathfrak g\)
because \(\sigma\) is a conjugate-linear involution. The real-linear maps
`clozelLieRe` and `clozelLieIm` are \(Y\mapsto A\) and \(Y\mapsto B\).

- `clozelComplexMap`: the complex-linear map
  \(\mathbb C\otimes_{\mathbb R}\mathfrak g\to M_n(\mathbb C)\),
  \(z\otimes X\mapsto zX\) (`clozelComplexMap_tmul`), obtained by
  extension of scalars from the inclusion of \(\mathfrak g\).
- `clozelComplexInv`: \(Y\mapsto 1\otimes A+i\otimes B\).
- `clozelComplexInv_map` and `clozelComplexMap_inv`: the two maps are
  inverse. The first is checked on pure tensors \(z\otimes X\), using
  `clozelLieRe_smul` and `clozelLieIm_smul`
  (\(A(zX)=\operatorname{Re}z\,X\), \(B(zX)=\operatorname{Im}z\,X\) for
  \(X\in\mathfrak g\)); the second is \(A+iB=Y\).
- `clozelComplexMap_lie`: the map sends the bracket of the
  complexification to the matrix commutator; on pure tensors
  \([z\otimes X,w\otimes Y]=zw\otimes[X,Y]\).
- `clozelComplexLieEquiv n`: the resulting isomorphism of complex Lie
  algebras \(\mathbb C\otimes_{\mathbb R}\mathfrak u(n-1,1)\cong
  \mathrm{Unit}\to M_n(\mathbb C)\), with `clozelComplexLieEquiv_tmul`
  (\(z\otimes X\mapsto zX\)) as a simp lemma.

This is the standard identification \(\mathfrak u(p,q)_{\mathbb C}\cong
\mathfrak{gl}(p+q,\mathbb C)\) (Knapp, *Representation Theory of
Semisimple Groups*, 1986, Chapter I).
