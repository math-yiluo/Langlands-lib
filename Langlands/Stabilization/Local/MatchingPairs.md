# Matching pairs over a splitting field

`Langlands.Stabilization.Local.MatchingPairs.Statement` combines the two
uses of the splitting character in Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 2, X.7.5–X.7.6, pp. 1234–1237.
The group law for cocycles follows vol. 1, I.1.12, p. 17. The target of
the sharp map is the presentation after I.2.7 (2), p. 42, reproduced
as (*) on p. 1235 of vol. 2.

Let \(F\) be a number field and \(E/F\) a finite Galois splitting
extension. Use a global Weil system, a based datum \(D\), a finite
order twist \(\theta\) preserving the base and an action of
\(\mathrm{Gal}(E/F)\) on the datum commuting with \(\theta\).
For a strongly regular \(g\), `XE A g` indexes elliptic data in
the given charts together with stable classes matching \(g\), modulo
the outer automorphism action. Take a `PairFiniteness.Marking` of
these pairs in a common `Frame`. Assume `MatrixParameter.Compatible`
for the reference lifts and `MatrixParameter.Coordinates` for each
pair in that marking.

For each pair \(p\) the proposition gives a two-term class \(P_p\)
represented by the prescribed cosets and torus element, and a continuous
homomorphism \(\chi_p\) from the idèle classes of \(E\) to
\(\widehat U=Z(\widehat M)\widehat T^{\theta,0}/\widehat T^{\theta,0}\).
Pullback to the splitting kernel gives the first coordinate there.
Applying \(1-\theta\) to this restriction recovers the fixed twisting
cocycle in the matrix group.

* `component` at \(v\) evaluates \(\chi_p\) on the idèle class of
  \(t\in E_v^\times\) and takes the image of \((\chi_p(t),1)\) in (*).
  It is trivial exactly when the reference lift of a Weil element above
  this class, conjugated back by the marking, belongs to the endoscopic
  subgroup. The test holds for every such lift in the splitting kernel.
* `unramified V` requires trivial components on local units away from
  places over \(V\). If the only common Galois and twist invariant in
  the coroot span is zero, the subfamily satisfying this test is finite
  for every finite \(V\) of finite places of \(F\).
* At a finite place of \(F\) with a single place of \(E\) above it,
  localize using any local Weil map. If two localized classes agree,
  the pairs coincide or some sharp component distinguishes them outside
  any prescribed finite set of places of \(F\).

This is the part of the argument in torus coordinates. The geometric
inputs from the Endoscopy programme in MW I include realizing the
marking and coordinates for the norm correspondence and identifying
geometric localization with localization of the two-term class.
The use for automorphic characters also requires the MW I.2.7 comparison
of the sharp values with the parameters of the characters pulled back
by norm. These identifications and the existence of a suitable global
field and torus are outside this statement.
