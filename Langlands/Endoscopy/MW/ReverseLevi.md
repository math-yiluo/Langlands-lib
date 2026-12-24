# The reverse centralizer of a Levi in an endoscopic datum

`Langlands.Endoscopy.MW.ReverseLeviStatement` gives the matrix group part
of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.4, pp. 62–63. Here \(E=(\mathcal G',\widetilde s)\) is an
endoscopic datum for an ambient twisted matrix L-group. In the matrix
realization, a Levi of the endoscopic group is presented by `DatumLevi E`.
This consists of a subgroup \(C\leq\mathcal G'\) with a continuous
homomorphic section over the Weil group, with connected dual kernel
\(\widehat M'\), and with the Levi description
\[
  \widehat M'=Z_{\widehat G'}(T),\qquad
  T=Z(\widehat M')^{\Gamma,0}.
\]
`fixedCenterComponent` computes \(T\) as the identity component of the
dual elements of \(C\) commuting with all of \(C\). Commutation with all
lifts of the Weil group encodes fixedness on the center.

`DatumLevi.reverseGroup` and `DatumLevi.reverseSpace` take the commutants
of \(T\) in the ambient L-group and its twisted space. The parameter
\(\widetilde s\) can serve as the twist representative by `ParameterTwist`.
It belongs to the twisted commutant, which is the right translate of the
ordinary commutant by \((\widetilde s,1)\). The ordinary commutant maps
onto the Weil group and intersects \(\mathcal G'\) in \(C\). The forward
product of the connected dual centralizer of \(\widetilde s\) with \(C\)
recovers \(\mathcal G'\).

When the ambient dual centralizer of \(T\) is connected, the commutant
with this twist gives a `DualSubgroup` satisfying `IsJointLevi`. Its
jointly fixed center has identity component \(T\). The restricted datum
has subgroup \(C\), parameter \(\widetilde s\) and the original cocycle,
and is elliptic in this Levi. Connectedness here concerns the matrix
topology. The statement does not establish the geometric realization of
the input Levi or the connectedness theorem for torus centralizers.
The construction makes no assumption that the dual Levi corresponds to
a Levi space over the ground field. That correspondence and relevance of
the restricted datum are separate conditions in I.3.4.
