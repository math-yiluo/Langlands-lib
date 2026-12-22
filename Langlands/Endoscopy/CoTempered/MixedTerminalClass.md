# The adjusted class of an ordinary terminal quotient

`GLComplex.TerminalClass D X hX k` records two properties of the ordinary
matrix cut complex. It resolves its actual degree $k$ quotient up to that
degree, and the class of this quotient equals the support-adjusted Aubert
operator applied to $[X]$. This definition is internal to the comparison of
products on the mixed GL models. It uses the quotient convention of AGIKMS,
Definition B.2.2, printed p. 158. The opposite induction formula in Theorem
B.2.3(5), printed p. 159, motivates the application. Class equality alone
leaves the extension structure undetermined.

For positive $n$, `SupportAt.terminalClass` proves these two properties at
$k=\operatorname{length}(S)-1$ for every finite-length subquotient of
normalized induction from a finite-length quasicuspidal representation of
the Levi of $S$. The Levi representation may be reducible.

* `SupportAt.inductionOn` removes an irreducible subrepresentation and
  inducts on the number of composition factors. The two ends inherit the
  same support presentation. For a zero input, functoriality sends its
  identity, which is zero, to the identity and zero in every degree.
* For a simple input, concentration gives the signed class with sign
  $(-1)^{n-(k+1)}$. Effectivity of this class determines the support sign
  by `supportSign_eq_of_effective`.
* `TerminalClass.middle` uses the termwise exact sequence of ordinary
  complexes. The two resolutions give exactness below $k$ in the middle
  and a short exact sequence of the three terminal quotients. Additivity
  of the adjusted operator then gives the class formula in the middle.

For use in products, `SupportAt.cuspidal` also recovers a presentation by
individual supercuspidals for every irreducible input. The terminal quotient
in a support degree is nonzero by `irreducibleImage` and
`SupportAt.dualAt_iff`. All terms above any other support degree vanish.
Applying these bounds in both directions identifies the degree with the one
from the supercuspidal support.
