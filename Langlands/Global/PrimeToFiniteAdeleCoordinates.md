# Coordinates of prime-to-p finite-adelic tensors

Fix a natural number \(p\) and a vector space \(V\) over \(\mathbb Q\)
with a finite basis \(b\). The prime-to-\(p\) finite adeles
`PrimeToFiniteAdeles p` (module `Langlands/Global/PrimeToFiniteAdeles.lean`)
form the restricted product of the completions \(\mathbb Q_v\) over the
finite places \(v\) of \(\mathbb Q\) whose prime ideal does not contain
\(p\) (`PrimeToFinitePlace p`), relative to the completed integers. This
file shows that \(\mathbb A^{p}_f\otimes_{\mathbb Q}V\) is the restricted
product of the local spaces \(\mathbb Q_v\otimes_{\mathbb Q}V\) relative to
the lattices spanned by \(b\). This is the usual description of the adelic
points of a finite-dimensional space through a basis. The same construction
over all finite places is in `Langlands/Global/FiniteAlgebraAdelicCoordinates.lean`.

## Coordinates at the retained places

- `eval p v` evaluates a prime-to-\(p\) finite adele at the retained place
  \(v\), as a \(\mathbb Q\)-algebra map to the completion.
  `evalTensor p v` is its scalar extension
  \(\mathbb A^{p}_f\otimes V\to\mathbb Q_v\otimes V\).
- `repr_evalTensor`: the \(b\)-coordinates of `evalTensor p v x` are the
  values at \(v\) of the \(b\)-coordinates of \(x\).
- `EventuallyIntegral p b z`: a family \(z_v\in\mathbb Q_v\otimes V\) whose
  \(b\)-coordinates lie in the completed integers for all but finitely many
  \(v\).
- `ext_evalTensor`: two tensors with the same evaluations at every
  retained place are equal.
- `ofCoordinates p b z h` assembles an eventually integral family into a
  tensor, and `evalTensor_ofCoordinates` shows that its evaluations are the
  given family. `eventuallyIntegral_evalTensor`: conversely, the family of
  evaluations of any tensor is eventually integral.

## Coordinates in the ℓ-adic fields

For a retained place \(v\), `placePrime p v` is the rational prime \(\ell\)
generating the ideal of \(v\) (Mathlib's
`Rat.HeightOneSpectrum.primesEquiv`). `coprime_placePrime` shows that
\(\ell\) is coprime to \(p\). `placeEquiv p v` identifies \(\mathbb Q_v\)
with \(\mathbb Q_\ell\) as \(\mathbb Q\)-algebras by Mathlib's
`Rat.HeightOneSpectrum.adicCompletion.padicEquiv`. This is the
identification that `Langlands.Global.finiteAdeleToPadic` uses
(module `Langlands/AbelianScheme/Tate/AdelicPrimeScalars.lean`).
`placeEquiv_mem_range_iff`: an element of \(\mathbb Q_v\) is integral exactly when its image
lies in \(\mathbb Z_\ell\).

- `padicEval p v` and `padicEvalTensor p v` are the composites of `eval`
  and `evalTensor` with this identification, with values in
  \(\mathbb Q_\ell\) and \(\mathbb Q_\ell\otimes V\).
  `repr_padicEvalTensor` is the coordinate formula.
- `mem_padicSpan_iff`: for any prime \(\ell\), an element of
  \(\mathbb Q_\ell\otimes V\) lies in the \(\mathbb Z_\ell\)-span `padicSpan`
  (module `Langlands/Algebra/PadicLatticeDescent.lean`) of
  \(1\otimes L\), where \(L\) is the \(\mathbb Z\)-lattice spanned by \(b\),
  exactly when its \(b\)-coordinates lie in \(\mathbb Z_\ell\).
  `padicEvalTensor_mem_padicSpan_iff` combines this with the coordinate
  formula. The \(\ell\)-adic tensor of \(x\) lies in that span exactly
  when the \(b\)-coordinates of \(x\) are integral at \(v\).
- `ext_padicEvalTensor`: the \(\ell\)-adic tensors at all retained places
  determine the tensor.
- `PadicEventuallyIntegral p b z`: a family
  \(z_v\in\mathbb Q_{\ell_v}\otimes V\) lying in the \(\mathbb Z_{\ell_v}\)-span
  of \(1\otimes L\) for all but finitely many \(v\). `ofPadic p b z h`
  assembles such a family into a tensor, and `padicEvalTensor_ofPadic`
  shows that its \(\ell\)-adic tensors are the given family.
  `padicEventuallyIntegral_padicEvalTensor`: conversely, the family of
  \(\ell\)-adic tensors of any tensor is eventually integral.

## The ℓ-adic projection of the away scalar comparison

`rationalToPadic_rationalEquiv_symm` concerns a comparison `hAway`
(`PrimeToRationalProfiniteIntegerAdeleComparison h p`, for \(p\neq 0\)) of the rationalized
prime-to-\(p\) profinite integers \(\mathbb Q\otimes\widehat{\mathbb Z}^{p}\) with
\(\mathbb A^{p}_f\). For each retained place \(v\) with prime \(\ell\), the
\(\ell\)-adic projection `PrimeToProfiniteIntegerRing.rationalToPadic` of the
inverse comparison is `padicEval p v`. The comparison is a chosen witness of a
proposition, so the statement holds for every such witness.

The proof extends a prime-to-\(p\) finite adele by zero at the places
containing \(p\) (`ratFiniteAdelesSplit`). The inverse away comparison of
the restriction is the restriction of the inverse full comparison
(`rationalEquiv_symm_restrict`). The \(\ell\)-adic projection commutes with
that restriction (`rationalToPadic_restrict`). For the full comparison,
the \(\ell\)-adic projection is evaluation at \(v\)
(`RationalProfiniteIntegerAdeleComparison.rationalEquiv_symm_toPadic`).
