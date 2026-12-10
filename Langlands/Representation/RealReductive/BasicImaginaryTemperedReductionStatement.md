# Reduction of the imaginary-exponent basic decomposition to unitary induction

`BasicImaginaryTemperedReductionStatement` says that three statements together
imply `BasicImaginaryTemperedStatement R` for every linear real reductive group
\(G\) with structure `R` and every choice of the Borel measurable structures on
`⊤ : Subgroup G` and on \({}^{0}G\) that the target asks for:

- `InductionBasicStatement`: normalized induction from unitary data with
  imaginary exponent is unitary; induction in stages holds; and for
  irreducible unitary data one \(K\)-type multiplicity bound works at every
  complex exponent, with every induced representation admissible;
- `TemperedInductionDecompositionStatement`: for connected real points,
  normalized induction from an irreducible tempered representation with
  imaginary exponent is a finite orthogonal sum of irreducible tempered
  representations. The summands and the induced action share the central
  character of \(G\) and the infinitesimal character;
- `NondegenerateLimitTemperedStatement`: a unitary nondegenerate limit of
  discrete series is tempered on the norm-one group.

The file states this implication and does not prove it.

## Why it holds

Let \(\delta,\nu\) be basic data for a parabolic pair \(P=MAN\), with the
component of \(\nu\) orthogonal to \(\mathfrak a_G\) imaginary. This is the
situation of Clozel–Delorme (1990), §2.1, printed p. 198.

1. *The inducing representation is irreducible and tempered.* By the
   definition of `IsBasicData`, \(\delta\) is either an irreducible discrete
   series of \(M\), which is tempered by `isTempered_of_isDiscreteSeries`, or
   a unitary nondegenerate limit of discrete series, which is tempered by
   `NondegenerateLimitTemperedStatement`. In both cases \(\delta\) is
   irreducible and unitary.
2. *The positive twist.* The real part of \(\nu\) vanishes on the part of
   \(\mathfrak a_P\) orthogonal to \(\mathfrak a_G\), so it is a real form on
   \(\mathfrak a_G\). It defines a continuous character
   \(c\colon G\to\mathbb R_{>0}\) that is trivial on \({}^{0}G\), which
   contains \(K\), \(M\) and \(N\), with \(c(\exp X)=e^{\operatorname{Re}\nu(X)}\)
   for \(X\in\mathfrak a_P\). Put \(\eta=\nu-\operatorname{Re}\nu\), an
   imaginary exponent. Multiplication by \(c\) carries the induced functions
   for \(\eta\) onto those for \(\nu\) and commutes with restriction to \(K\),
   where both spaces are realized. So the two induced spaces agree, and
   \(\pi_{\delta,\nu}(g)=c(g)\,\pi_{\delta,\eta}(g)\).
3. *Decomposition and central character.* By `InductionBasicStatement`,
   \(\pi_{\delta,\eta}\) is unitary. By
   `TemperedInductionDecompositionStatement` it is a finite orthogonal sum
   of irreducible tempered summands, all with the central character of
   \(\pi_{\delta,\eta}\). Twisting each summand by \(c\) gives the summands of
   \(\pi_{\delta,\nu}\). They are again irreducible; they are tempered and
   \(\pi_{\delta,\nu}\) is unitary on \({}^{0}G\) because \(c\) is trivial
   there; and they share the central character of \(\pi_{\delta,\nu}\),
   which is that of \(\pi_{\delta,\eta}\) multiplied by \(c\).
4. *Traces.* The \(K\)-type bound of `InductionBasicStatement` and inner type
   for connected real points (`innerType`) let `globalCharacter` make the
   integrated operators of \(\pi_{\delta,\nu}\) and of its summands trace
   class, both for smooth compactly supported functions on \(G\) and for the
   test functions `TestFunction R χ` integrated over \({}^{0}G\). Writing
   the identity of the induced space as the sum of the orthogonal
   projections onto the summands and using cyclicity of the operator trace
   splits each trace of \(\pi_{\delta,\nu}\) into the sum of the traces of
   the summands.
