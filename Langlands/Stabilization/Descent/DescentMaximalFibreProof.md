# Counting the distinguished triple in MW VII.9.7

`descentMaximalFibre` proves [DescentMaximalFibreStatement](DescentMaximalFibre.md).
It counts a given admissible triple \(z=(t,q)\) over the global equivalence
class of \(D_0\). This is the uniqueness step of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.9.7,
pp. 931–932, with the factors of VII.5.1, pp. 812–814.

## The torus and the outer group

Write \(W\) for the parent Weyl group and \(W'\) for the Weyl group
at the index `K.q t`. The kernel of `K.toOuter t` has order \(|W'|\)
by `K.kernel`. The supplied equivalence identifies this order with
\(|W|\). Thus the two inequalities

\[
 |\ker(\mathrm{toOuter}_t)| \leq |\operatorname{Stab}_W(t)| \leq |W|
\]

are equalities. The lemma `fullKernel` uses finiteness to conclude that
the stabilizer is all of \(W\) and the kernel is the whole stabilizer.
The orbit is therefore \(\{t\}\), which `K.orbit` identifies with the
fibre of `K.q`. By `K.surj`, each outer automorphism is the image of a
kernel element, hence is the identity.

## The normalized pair and its weight

For any admissible pair \(x\) at \(t\), `Adjusts` gives
\((K.\mathrm{raw}\ t\ x).\mu=p.\mu\). The hypothesis on the raw map
then gives \(x.\mu=q.\mu\). Both pairs are normalized. Since the
connected centralizer Weyl group at \(q.\mu\) is all of \(W'\), every
pointwise left correction of the cocycle belongs to it. Thus \(x\) and
\(q\) both satisfy the normalization criterion for \(q\), and uniqueness
in `ChamberParametersStatement` gives \(x=q\). The given triple supplies
membership of \(q\) in the admissible set.

The same full centralizer hypothesis and `Chambers.fixed` show that
all of \(W'\) fixes \(q.\mu\). The last clause of `ChamberParametersStatement`
now identifies the normalized fibre over `q.classOf` with a singleton
whose cocycle is trivial. Since \(q\) lies in that fibre, its cocycle is
trivial. `ChamberFibreStatement` gives \(\operatorname{Fix}(q)=\{1\}\).
Consequently the two factors in `DescentMarking.weight` multiply to
\(|W'|\cdot 1=|W|\) in \(\mathbb C\).

## The global class and each profile

For two triples over \(D_0\), compose the first global equivalence to
\(D_0\) with the inverse of the second. `Family.distinct` then identifies
their family indices. The singleton torus fibre identifies their first
coordinates, after which the singleton admissible set identifies their
second coordinates. This proves `Over K p D₀ y ↔ y = z` using the given
membership of \(z\) for the reverse implication.

For any comparison `C`, a triple in this class must therefore project to
`C.π z`. At that index, in each profile, apply the inverse row bijection
to a row index. Its underlying triple is \(z\) exactly when the inverse
image equals \(z\) equipped with the projection proof. Applying the
bijection back singles out the row index in `Projected`. Other triples
may lie in the same projection fibre.
