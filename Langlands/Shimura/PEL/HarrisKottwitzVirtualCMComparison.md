# Rational away comparison and the CM period identity

For a regular virtual reference, `diagonalImage` chooses an image of the rational diagonal idempotent on its abelian variety. Existence follows from the splitting of rational idempotents. This is the abelian part on which the CM field acts with multiplicity one.

`exists_cmPeriodData` starts with any diagonal image, CM lift with an equivariant isogeny, trace basis, complex exponential system, and unit $a$ whose diagonal functional is nonzero. It gives a rational change $b$ with an away frame, a regular period frame, a Riemann form, and a nonzero field element $c$. The pullback of the reference polarization along the isogeny translated by $a$ is obtained from the averaged polarization by precomposition with $c$. For the corresponding averaged normalized period form $B$, the identity is

$$B(1,c(xb))=\operatorname{diagonalFunctional}(a)(x).$$

Indeed, `exists_cmWeilFrame` identifies the diagonal Weil row at $y$ with $B(1,cy)$ and gives the pullback formula. The diagonal frame comparison supplies $b$ and evaluates that row at $xb$. A prime distinct from the residue characteristic gives a nontrivial evaluation of the away adeles, as needed by the comparison. If $c$ vanished, so would the entire diagonal functional.

`exists_rationalAwayFrame` chooses such a unit, an exponential system, the diagonal image, a lift and a trace basis. Thus an away frame exists for some rational change of every supplied reference satisfying the regular virtual conditions and equipped with the stated comparison inputs. This construction isolates the away component of the virtual polarization comparison. It does not impose a parity condition at the remaining places.
