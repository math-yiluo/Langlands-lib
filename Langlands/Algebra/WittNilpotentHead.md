# Nilpotent initial entries in Witt polynomials

`aeval_eq_of_nilpotent_head` applies to an integral
polynomial of Witt weight \(p^n\). A chosen set of inputs
carries weights \(p^i\), and the other inputs carry weight
zero. If both evaluations use values in \(I\) on the chosen
inputs up through index \(m\), with \(I^{m+1}=0\) and
\(m\le n\), the evaluations agree whenever their only
differences are at index zero of the chosen inputs.

For a monomial using such an index-zero variable, the
total weight from its chosen variables up through index
\(m\) is divisible by \(p^m\). Indeed, all later weights
and the full weight are divisible by \(p^m\). Successively
carrying in base \(p\) shows that the early variables have
total exponent at least \(m+1\). Their product falls in
the zero ideal \(I^{m+1}\). Every other monomial has the
same value in both evaluations.

This is the nilpotent-tail argument used in forming the
stable coordinates of Witt covectors. See Fontaine,
*Groupes p-divisibles sur les corps locaux*, Chapter II,
§§1.4–1.6, pp. 73–80.
[Fontaine](https://numdam.org/item/AST_1977__47-48__1_0/)
