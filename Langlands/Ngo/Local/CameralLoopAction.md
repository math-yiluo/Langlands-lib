# Arithmetic maps on the generic cameral group and on loops

`Langlands.Ngo.Local.CameralLoopActionStatement` supplies the two
maps of points used for arithmetic transport in
`PicardComponentNaturalityStatement`. The argument derives from
the description by a chosen cameral point in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§3.7.3 and 3.9, and the
arithmetic comparison of §8.2.4.

Let the generic cover of the disc have degree the order of the Weyl
group. Take a finite Galois splitting field \(L\) with a branch
\(y\) whose Weyl translates are distinct. Suppose inertia surjects
onto the Galois group by \(\theta\), and acts on \(y\) via the
given homomorphism \(\pi\) into the Weyl group. Write \(\alpha\)
for its representation on the character lattice \(X\).

Take a field endomorphism \(\phi\) of \(L\) and an integral linear
map \(b\) of \(X\). Suppose for every \(i'\) in inertia there is
an \(i\) with
\[
\phi\theta_i=\theta_{i'}\phi,\qquad b\alpha_{i'}=\alpha_i b.
\]
On generic points of the fixed Weil restriction there is a unique
map \(S\) whose evaluation at \(y\) satisfies
\[
  \operatorname{ev}_y(S p)(x)=\phi(\operatorname{ev}_y(p)(b x)).
\]
This map is a group homomorphism. If both \(\phi\) and \(b\) are
bijective, so is \(S\).

For a comparison \(i:J\to G\) of disc models inducing a bijection
on loops and a bijective homomorphism \(l\) from the loops of
\(G\) to these generic points, put \(w_0=l\circ\mathrm{targetLoop}(i)\).
There is a homomorphism \(R\) on the loops of \(J\) with
\(w_0R=Sw_0\). Even the corresponding equality after evaluation
determines \(R\) among all maps of loops. Bijectivity of \(S\)
implies bijectivity of \(R\).
