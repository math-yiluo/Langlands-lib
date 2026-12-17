# Twisted mass for a weak group action

This is the groupoid calculation for passing to geometric isomorphism
classes in the Deligne–Mumford case of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §§8.1.2–6, pp. 136–138.

A `WeakAction` of a group \(P\) is a pseudofunctor from the one-object
category of \(P\) to categories. Write \(C\) for its fibre, and \(T_p\)
for translation by \(p\). Composition in the base sends first \(p\),
then \(q\) to \(qp\). The Grothendieck construction `Transporter` has
objects identified with those of \(C\). An arrow from \(x\) to \(y\)
consists of \(p\in P\) and an arrow \(T_p x\to y\) in \(C\). Composition
uses the comparison \(T_{qp}\simeq T_q T_p\).

Fix an automorphism \(\sigma\) of \(P\). The datum `Equivariant` is a
strong transformation to the action precomposed with \(\sigma\). Its
component \(F\) on the fibre has coherent identifications
\(FT_p\simeq T_{\sigma(p)}F\). Applying the Grothendieck construction
and then `transportLabels` defines `frobenius` on transporters. The
latter functor changes each base arrow by the functor on bases, using
its identity and composition laws to compare the two fibre maps.

A fixed object is an object \(x\) with a transporter isomorphism from
its Frobenius translate to \(x\). For a groupoid \(C\) this amounts to
\(p\in P\) and an isomorphism \(T_p F x\simeq x\). An arrow with label
\(h\) between fixed objects of labels \(p,q\) satisfies
\(q\sigma(h)=hp\). Thus `weight` takes the value \(\chi(p)\) and is
constant on arrows for every \(\sigma\)-invariant character \(\chi\).

`TransporterMassStatement` assumes that \(C\) is a groupoid with finite
automorphism groups. A surjection \(c:C\to M\) on objects identifies
precisely the isomorphic pairs and intertwines translations and Frobenius
with a given action on \(M\) and a permutation \(\tau\) of \(M\).
The statement asserts that the transporter is a groupoid. If the
groupoid of twists \((m,p)\) satisfying \(p\tau(m)=m\) is finite, so
is the groupoid of fixed objects, and their character-weighted
cardinalities agree over any characteristic zero field.

The comparison comes from sending a transporter to its label over the
corresponding classes. A label taking one class to another lifts by
choosing an isomorphism in \(C\). The kernel at an object is identified
with its automorphisms using \(T_1\simeq\mathrm{id}\). These are the
fullness and finite kernel conditions of `CoarseTwistsStatement`.
The identity labels compare the Frobenius functors, so the weight
on a fixed object reads the original label without any correction.
