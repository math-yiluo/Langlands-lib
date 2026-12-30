# Standard base change in lower degree for quasi-split unitary groups

`QuasiSplitUnitary.TemperedStandardLiftBelow` is a condition on the
principal transfer data of a fixed packet system `L` over \(W_F\).
Here \(E/F\) is a quadratic extension of p-adic fields, `E'` is its model
in the common closure, and `κ` identifies that model with \(E\) over
\(F\). The kernel of the quadratic character `q` must equal the Weil
subgroup of `E'`.

## What the condition fixes

For a key `x` of the table `some q` with tempered parameter and degree
\(n<N\), write `D` for the principal data `(L.transfer (some q)).gl x`.
There must be a topological group isomorphism \(e\) from \(GL_n(E)\) onto
the group in `D`. `standardLiftRep` is the pullback of its representation
by \(e\). The same isomorphism must satisfy the following requirements.

* It carries `glTwist` to `D.twist`. The twist on matrices first applies
  the nontrivial automorphism of \(E/F\) entrywise and then takes inverse
  transpose conjugated by the signed antidiagonal matrix.
* `D.extension` agrees on all vectors with the operator of a
  `WhittakerTwist`. This operator intertwines the representation with
  its twist and preserves a nonzero Whittaker functional. The character
  on upper unitriangular matrices evaluates \(\psi_F\) at the trace to
  \(F\) of the sum of the entries immediately above the diagonal.
* A tempered representative of the given parameter restricts at Arthur
  coordinate one to an L-parameter whose standard representation on the
  extension is \(\phi_0\). For \(n>0\), `IsGLParameterOf` requires that
  `standardLiftRep` correspond to \(\phi_0\) by the chosen GL map `cGL`
  through `intermediateWeilOf F E E' κ`.

The intended use takes a nontrivial additive character of \(F\). The
predicate constrains the local GL data, leaving the transfer of test
functions and compatibility with a global parameter as separate issues.

## Origin

C. P. Mok, *Endoscopic classification of representations of quasi-split
unitary groups*, arXiv:1206.0882v5, §2.2, p. 11, describes standard base
change by restriction. The Whittaker datum of §3.1, p. 42, uses the sum
of the simple root coordinates. On restriction of scalars the two
conjugate coordinates for each simple root contribute their trace. See
§3.2, p. 45, for the Whittaker extension and Theorem 3.2.1(a), (3.2.8),
pp. 48–49, for its place in twisted transfer. The choice here is the
standard embedding with trivial auxiliary character. These definitions
express a lower-degree hypothesis and do not prove the transfer identity.
