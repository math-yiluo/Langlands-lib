# A single local factor of a Weil restriction

Let $L/F$ be an extension of number fields and $W$ an affine group over $F$
identified with the Weil restriction of an affine group $G$ locally of finite
type over $L$. Write $e$ for the resulting isomorphism on adelic points.
For $q$ over $p$, insert a point of $G(L_q)$ at $q$, apply $e^{-1}$ and
read the result at $p$. This defines $i_q$ with values in $W(F_p)$.
In the opposite direction, insertion at $p$ followed by $e$ and projection
at $q$ defines $r_q$.

`WeilLocalFactorsStatement` says that $r_q(x_p)=e(x)_q$ for an adelic
point $x$, and that inserting $i_q(g)$ at $p$ and applying $e$ gives
exactly $g$ at $q$ and the identity elsewhere. Moreover
$i_q(r_q(k))^{-1}k$ commutes with $i_q(G(L_q))$ for each $k \in W(F_p)$.
This covers both finite and infinite places.

These are local consequences of the tensor comparison in
`Langlands.Global.AdelicWeilNormOneComparison` and the insertion maps in
`Langlands.Global.AdelicLocalInclusion`. The last assertion isolates the
commuting complement used in `Langlands.Endoscopy.Tempered.StandardFactors`.
