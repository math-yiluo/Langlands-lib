# Equivariance by testing on the section orbit

`sectionExtensionEquivariance` proves
`SectionExtensionEquivarianceStatement`. The argument makes explicit the
conjugation identity used when twisting in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §2.2, printed p. 31. The proof assumes a
comparison homomorphism whose restriction to the open is the canonical
transport. It uses schematic density of the section orbit and makes no
codimension assumption.

First evaluate the equality defining `IsCanonicalTransport` on a
point of the source stabilizer. Pulling that point to the
base-changed group and projecting back converts `conjugationFamily` to
ordinary conjugation in the group of points. The projection identities
for the isomorphisms comparing successive pullbacks give the following
formula on the open. If $a$ takes $\epsilon(\chi(x))$ to $x$, then
$f(x,j)=a j a^{-1}$, viewing $j$ in the ambient group. A point with
such a transporter factors through the given open because it factors
through the section orbit. Since $ga$ takes the same section point to
$gx$, the formula gives $f(gx,j)=g f(x,j) g^{-1}$. Taking the transporter
to be the identity at the section gives `IsSectionExtension.value_at_section`.

For a flat map $x:T\to Z$, pull the section orbit back to $T$. This
supplies a transporter. The projection to $T$ is schematically dominant
because flat base change along $x$ preserves schematic dominance of the
quasi-compact orbit map. Evaluation commutes with pullback by
`sectionValue_naturality`. Separatedness of $G$ therefore gives the
identity on $T$ itself.

Finally use the universal triple on $G\times_S\chi^*J$. Its projection
to $Z$ is a composite of flat maps by the assumptions on $G$ and $J$.
Every triple of test points is obtained by pullback from this one.
Another application of naturality removes the flatness condition on the
individual test.
