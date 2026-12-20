# Pinned products in even orthogonal groups

`Langlands.Endoscopy.ClassicalTits.Even.ApplicationStatement` applies
`Frame.Path` of `TitsApplication` to both even orthogonal groups in
dimension $2m+2$ over a p-adic field $F$. The matrix coordinates are split
using a root $r$ of the plane parameter $d$ in a characteristic-zero
extension $K$ of $F$.
The statement takes arbitrary triples of standard flags. For the special
orthogonal group it uses the standard parabolics. For the full group it
includes existence of parabolic data with the standard parabolic, Levi
and unipotent subgroups `fullP`, `fullM` and `fullN` of `TitsEvenFull`.
The product law applies to any data with the same Levi subgroups.

The relative actions transport **connected** Levis. In the special group
only even flip counts are allowed. In the full group an odd count uses the
reduced product for $w_T\epsilon^{-1}$ followed on the right by the
middle swap, in the splitting of AGIKMS §1.7, p. 24 and A.3, pp. 140–142.
`Frame.Pinned` requires transport of the Borel pairs and prescribes the
conjugation of the absolute diagonal torus.

For representatives $g,f,j$ of $a,b,ba$, the formula of AGIKMS Lemma 1.7.1
and A.6, p. 153, takes the form
$$
fg=j\,x(-1),\qquad
x=\sum_{\alpha>0,\ a\alpha<0,\ ba\alpha>0}\alpha^\vee .
$$
This is the source version of Langlands–Shelstad, *On the definition of
transfer factors*, Lemma 2.1.A, pp. 8–9 of the retained PDF. The exponent
lies in the split central lattice of the connected source Levi. Its value
at $-1$ is central in the entire source Levi and squares to one, including
when the residual group is $\mathrm O_2$.

For steps satisfying `Levi.FullRelative` the same three representatives
give intertwining lifts with `LiftProduct` and $p.z^{-1}=x(-1)$.
In the special group this condition follows from relativity. For a
disconnected extension of the source it requires matching extensions and
preservation of the last pair, since the distinguished reflection acts
there. The group identity itself applies throughout the connected-Levi
transporter.
