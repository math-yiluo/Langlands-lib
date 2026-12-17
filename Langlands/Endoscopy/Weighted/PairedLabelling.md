# The common label of a matched pair

Fix a nonstandard Levi pair with a common finite action and a common
map $\pi_0$ from the Galois group of a finite field $k$. Work over
two local fields with residue coordinates in $k$. In particular both
residue cardinalities equal $|k|$ by `FieldFrame.card`.

For one field `PairedLabelling` consists of the toral unit tests over
the separable closure and tame field, the map $j$ on absolute regular
parameters prescribed by the character comparison, and the individual
labellings $f_1,f_2$ on the same tame grading. Each labelling is onto
its stable admissible label space, its graph is the orbit label relation
on a tame representative, and it tests integrality in degree zero.
There is no joint condition on the two labellings.

Given these data for each field and the unit tests over $\bar k$,
`PairedLabellingStatement` asserts the following.

* Transport on lists preserves and reflects admissibility. On stable
  admissible orbits it induces a common bijection $J$ preserving and
  reflecting every lower bound on the depths.
* In each field $f_2(jb)=J(f_1(b))$, and $j$ preserves and reflects
  integrality.
* For parameters $b,c$ over the two fields,
  $f_1(b)=f'_1(c)$ if and only if $f_2(jb)=f'_2(j'c)$.
  For every $c$ such a $b$ exists, with integrality equivalent on each
  corresponding pair across fields. One can exchange the two fields.

Thus the same lift works for both sides, including the nonintegral
regular locus. The assertion takes the individual labellings as input.
It makes no comparison of the ordinary conjugacy classes inside a stable
class or of the stable integral values.

This is the simultaneous form of the matching problem arising from
the single-datum labels in J.-L. Waldspurger, *Endoscopie et changement
de caractéristique, intégrales orbitales pondérées*, §§6.1–2, pp. 1795–1796
and §7.1, pp. 1809–1811 (`waldspurger-2009-changement-integrales-ponderees`,
SHA-256 `583f1ed637c67f873e3d085b185cbc47efc7767b38c845a674df406e03e4ff51`).
The comparison on the character spaces comes from C. Halleck-Dubé,
*The weighted fundamental lemma for non-split groups*, Definitions
17.1 and 17.3–4 and Proposition 17.5, pp. 172–173 (`halleck-dube-2611-26750-v1`,
SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`).
