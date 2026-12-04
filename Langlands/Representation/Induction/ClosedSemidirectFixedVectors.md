# Fixed vectors of normalized induction under a compact open subgroup

This module proves the general form of the identity "an induced function fixed by
\(K\) is determined by its value at the identity". The argument is the standard one for
\(G=PK\) and is used in the proof of Kazhdan–Patterson, Lemma I.1.3. It works in the
setting of the Library's closed semidirect induction (`Langlands.ClosedSemidirect`).

## Setting

Let \(G\) be a locally compact nonarchimedean group and \(T\) a closed semidirect triple
in \(G\): a closed subgroup \(P=U\rtimes M\), its Levi factor \(M\) with projection
\(P\to M\), and its half modulus \(\delta^{1/2}\). Let \(\chi\) be a `Character T`: an
\(M\)-invariant locally constant character \(\theta\) of \(U\), inflated to \(P\) by
\(um\mapsto\theta(u)\). For a smooth representation \(A\) of \(M\), the normalized induction
`χ.normalizedInductionFunctor.obj A` consists of the smooth functions \(f\colon G\to A\)
with \(f(pg)=\chi(p)\,\delta^{1/2}(\bar p)\,A(\bar p)f(g)\). Here \(\bar p\) is the Levi
component of \(p\). The group acts by right translation.

Let \(K\) be an open subgroup of \(G\) (`OpenSubgroup G`). The hypotheses are:

- `hK`: \(K\) is compact;
- `hPK`: \(G=PK\), every \(g\) being \(pk\) with \(p\in P\), \(k\in K\);
- `hproj`: the Levi component of every element of \(P\cap K\) lies in \(K\);
- `hinf`: the inflation of \(\chi\) is trivial on \(P\cap K\).

`leviInter K` is the subgroup \(M\cap K\) of \(M\).

## Results

- `halfModulus_eq_one_of_mem_compactOpen`: \(\delta^{1/2}\) is trivial on \(M\cap K\). This
  is `HaarModulus.closedHalfCharacter_eq_one_of_mem_compactOpen` for the compact open
  subgroup \(K\).
- `inducingRepresentation_apply_of_mem`: an element \(p\in P\cap K\) acts through the
  inducing representation as the identity on the vectors of \(A\) fixed by \(M\cap K\).
- `fixedExtension`, `fixedExtension_eq`, `fixedExtensionFunction`: for \(v\in A^{M\cap K}\),
  the function \(pk\mapsto \chi(p)\delta^{1/2}(\bar p)A(\bar p)v\) is well defined. Two
  decompositions \(pk=p'k'\) differ by \(p^{-1}p'\in P\cap K\), which acts trivially on
  \(v\). The function is left \(P\)-covariant and right \(K\)-invariant, hence smooth, and
  so defines an element of the normalized induction. The decomposition is chosen with
  `iwasawaP` and `iwasawaK`, and `iwasawa_spec` records \(g=pk\).
- `eval_one_mem_fixedVectors`: the value at the identity of a \(K\)-fixed induced
  function is fixed by \(M\cap K\). For \(m\in M\cap K\),
  \(A(m)f(1)=f(m)=f(1\cdot m)=f(1)\), since the inflation of \(\chi\) is trivial on \(M\)
  and \(\delta^{1/2}(m)=1\).
- `fixedVectorsEvalEquiv`: evaluation at the identity is a \(\mathbb C\)-linear isomorphism
  \[
  \bigl(\operatorname{Ind}_P^G A\bigr)^{K}\;\cong\;A^{M\cap K},
  \]
  with inverse \(v\mapsto\) `fixedExtensionFunction`. A \(K\)-fixed \(f\) satisfies
  \(f(pk)=f(p)=\chi(p)\delta^{1/2}(\bar p)A(\bar p)f(1)\), which gives injectivity and the
  left inverse identity.
- `lift_rank_fixedVectors_normalizedInduction` and
  `rank_fixedVectors_normalizedInduction_eq_one_iff`: the two fixed spaces have the same
  rank (after universe lifts), and in particular one is a line exactly when the other is.
