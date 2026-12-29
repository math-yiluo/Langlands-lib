# Distinguished completions for ordinary and unitary groups

The field choice on p. 396 before Proposition 7.2.1 in Arthur,
*The Endoscopic Classification of Representations*, requires a totally
real number field with a prescribed completion in the $p$-adic case.
Mok, *Endoscopic classification of representations of quasi-split
unitary groups*, Proposition 8.3.1, pp. 236–237, also requires a totally
imaginary quadratic extension realizing the local quadratic extension
at a nonsplit place.

`LateFieldsStatement` gives these fields for a characteristic-zero
nonarchimedean local field $F$. The fields in this statement belong to
`Type`. It first chooses a totally real number field $K$, a finite place
$u$ and a bicontinuous ring isomorphism $F \simeq K_u$. For this same
choice, take any quadratic extension $Q/F$ with nonidentity $F$-algebra
involution $c$. Give $Q$ a Hausdorff additive group topology with
continuous scalar action. For any finite set $S$ of finite places of $K$
away from $u$, there exists a totally imaginary quadratic extension
$E/K$ with the following properties.

* There is exactly one place $w$ above $u$.
* A bicontinuous ring isomorphism $Q \simeq E_w$ extends the specified
  map on $F$ and intertwines $c$ with the extension to $E_w$ of complex
  conjugation over $K$.
* At every place in $S$ the local center with conjugation is split, in
  the sense of `Shimura.FiniteUnitary.IsSplitPlace`.

The freedom to choose $S$ is an extra arithmetic refinement obtained by
prescribing the trivial square class at these places. It permits excluding
small primes from nonsplit behavior away from $u$. It gives no control
of splitting or ramification outside $S \cup \{u\}$. In particular $S$
is separate from the nonsplit auxiliary places of Mok. Identification
of Weil groups, parameters, packets and global cuspidal data needs further
input beyond these field isomorphisms.
