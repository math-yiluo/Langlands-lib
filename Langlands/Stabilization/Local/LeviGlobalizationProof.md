# Globalizing the Levi pair with exact central restriction

`Langlands.Stabilization.Local.LeviGlobalization.globalize` proves
`LeviGlobalization.Statement`. The argument combines the comparison
and extension steps of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.9, pp. 1251–1253, for the cohomological
part of X.7.4 at a finite place.

The finite Galois projection of the local Weil group is surjective.
Apply `LeviComparison.compare_classes` to lift \(y\) to a cocycle
\(x_0\) for the full complex. Its projection is \(y\) as a pair, and
its central image is the class of \(a_0\). Apply
`PadicGlobalization.globalize` to \(x_0\). This supplies a finite
abelian extension \(E_0/K\) and a homomorphism \(\phi\). Now take a
finite Galois extension \(E/F\) with a unique place \(v\) above \(p\),
the compatible embedding of \(K\) into \(E_v\) extending to \(E_0\),
and a local Weil map \(j\) as in the statement. For this realization
the same theorem gives the quotient \(\pi\), a class \(z\) with the
specified norm character, and a representative \(x\) of its
localization. Both coordinates of \(x\) are those of \(x_0\).

The two local complexes use different finite groups. In
`reindex_image` we use the identity \(\pi qj=r\) to view the
original action on the local Weil group as the new one. The same
torus element, central cocycle and change of cocycle representative
then witness the central image relation for \(x\).

By `CentralImage.centralize`, \(z\) has a central image. Choose a
cocycle \(a_1\) representing it. Compatibility with restriction and
uniqueness of the local central image imply that \(a_0\) and
\(a_1\circ j\) have equal classes. Write \(\alpha\) for the action
`CentralImage.action` of the global Weil group on the dual centre,
through \(\sigma\pi q\). The quotient definition of cohomology gives a
central element \(t\) with
\[
 t\,\alpha(j(w))(t^{-1})=a_0(w)/a_1(j(w)).
\]
The private lemma `correct` forms the global coboundary
\(d(g)=t\,\alpha(g)(t^{-1})\). Its coordinates are continuous since
the action factors through the continuous projection to a discrete
finite Galois group. The cocycle law follows by cancellation of
\(\alpha(g)(t^{-1})\,\alpha(g)(t)\). Thus
\(a=d\,a_1\) represents the same global class and restricts exactly to
\(a_0\). `central_lift` applies this correction, leaving the twisted
class and its restriction character unchanged.
