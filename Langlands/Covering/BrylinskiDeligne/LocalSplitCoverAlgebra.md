# Algebraic identities in the \(n\)-fold cover of a split reductive group

The module `Langlands.Covering.BrylinskiDeligne.LocalSplitCoverAlgebra`
collects the group-theoretic identities that the existence of the cover
topology needs (`LocalSplitCoverSigma`, `LocalSplitCoverLocal`). It has three
parts: an identity in Steinberg groups, Weyl conjugation in \(G(k)\), and
identities in the \(n\)-fold cover `Cover hζ S` of
`Langlands.Covering.BrylinskiDeligne.LocalSplitCover`.

## The rank-one exchange in a Steinberg group

Namespaces `Langlands.Covering.BrylinskiDeligne.SteinbergGroup` and
`...FullSteinbergGroup`, for a Steinberg presentation datum `D` over a field
\(F\).

`rootGenerator_mul_opposite`: for \(b\neq0\) and \(w=1+bc\neq0\),
\[
x_\alpha(c)\,x_{-\alpha}(b)=x_{-\alpha}(b/w)\cdot h_\alpha(w/b)\,h_\alpha(1/b)^{-1}\cdot x_\alpha(c/w),
\]
where \(h_\alpha(a)=w_\alpha(a)w_\alpha(-1)\) is the torus word. In
\(\mathrm{SL}_2\) both sides are the matrix
\(\begin{pmatrix}1+cb&c\\b&1\end{pmatrix}\), and the right side is its
decomposition in the big cell \(U^-TU^+\). The version in `SteinbergGroup`
holds in the Steinberg group of a datum of rank one. Its proof uses only
the relations of that group: additivity of the generators,
\(x_{-\alpha}(b)=x_\alpha(1/b)\,w_\alpha(-1/b)\,x_\alpha(1/b)\), the
expression of \(x_\alpha(a)\) through \(w_\alpha(a)\) and \(x_{-\alpha}(1/a)\)
(`weylWord_opposite`), the relation
\(x_{-\alpha}(z)\,w_\alpha(t)=w_\alpha(t)\,x_\alpha(-t^2z)\)
(`conj_weylWord_opposite_rootGenerator`), and \(w_\alpha(-t)=w_\alpha(t)^{-1}\).
The version in `FullSteinbergGroup` is its image under the homomorphism
`ofSteinberg D .one` from the rank-one Steinberg group into the full
Steinberg group.

## Weyl conjugation of root points

- In namespace `Langlands.Covering.BrylinskiDeligne.SplitK2Cover`, for a split
  pinning `p` of \(G\) with simply connected derived cover \(C\), pinning `q`
  and Chevalley model `M`: `chevalleyPoints q M` is the homomorphism from the
  points of the Chevalley model to \(G(k)\). The root points
  (`rootPoint_eq`) and the Weyl point `weylPoint q M i`, the image of the Weyl
  word of the full Steinberg group (`weylPoint_eq`), factor through it.
- `exists_conj_rootPoint` applies \(C(k)\to G(k)\) to the signed
  conjugation identity `exists_map_steinbergW_conj` for the pinning of \(C\).
  That identity uses `ChevalleyData.ChevGroup.weylPoint_eq_steinbergW`.
  The root and Weyl point identifications give
  \(n_i\,x_j(s)\,n_i^{-1}=x_{s_ij}(\pm s)\) in \(G(k)\), with the sign
  independent of \(s\).

## Identities in the \(n\)-fold cover

Namespace `Langlands.Covering.BrylinskiDeligne.LocalSplitCover`. Here \(F\) is
a nonarchimedean local field with a primitive \(n\)-th root of unity, and
`S` is a `SteinbergTorusCover`. \(\tilde x_\alpha\) is the root lift
`rootLift hζ S α`.

- `natCast_ne_zero`: \(n\neq0\) in \(F\). `rootsOfUnity_pow_eq_one`: \(a^n=1\)
  for \(a\in\mu_n(F)\).
- `pow_eq_pow_of_rightHom_eq`: two elements over the same point of \(G(F)\)
  differ by a central element of \(\mu_n(F)\), so they have the same \(n\)-th
  power.
- `eq_of_additive`: two additive maps \(F\to\) `Cover hζ S` over the same map
  to \(G(F)\) are equal. Indeed \(t=n\cdot(t/n)\), so
  \(f(t)=f(t/n)^n=g(t/n)^n=g(t)\). This replaces cohomological arguments: it
  holds whatever the residue characteristic.
- `rootLift_add`: \(\tilde x_\alpha(s+t)=\tilde x_\alpha(s)\tilde x_\alpha(t)\).
- `steinbergLift hζ S`: the homomorphism from the full Steinberg group to the
  cover, over the map `steinbergPoints` to \(G(F)\)
  (`rightHom_steinbergLift`). `weylLift hζ S i`: the image \(\tilde n_i\) of the Weyl word
  \(w_i(1)\), over \(n_i\) (`rightHom_weylLift`).
- `exists_conj_rootLift`: \(\tilde n_i\,\tilde x_j(s)\,\tilde n_i^{-1}
  =\tilde x_{s_ij}(\pm s)\). Both sides are additive in \(s\) and lie over the
  same points by `exists_conj_rootPoint`, so `eq_of_additive` applies.
- `sectionLift hζ S t`: the image of \((1,t)\) under the distinguished section
  `LocalTorusCover.sectionMap` of the torus cover, over \(t\in T(F)\).
  `sectionLift_mul_of_mem_left`, `sectionLift_mul_of_mem_right`: it is
  multiplicative when one factor lies in the subgroup
  `TorusSymbol.powerSubgroup p.torus n` of \(n\)-th powers, because the
  cocycle of the torus cover is a power of the Hilbert symbol and vanishes
  there.
- `torusLift_conj_rootLift`: conjugation by the image of an element \(y\) of
  the torus cover over \(t\) carries \(\tilde x_\alpha(s)\) to
  \(\tilde x_\alpha(\alpha(t)s)\). This is the conjugation axiom
  `S.conj_steinbergHom` of `SteinbergTorusCover`.
- `exists_steinbergLift_torusWord`: for a simple root \(\alpha_i\), write
  \(c_0=\eta(\alpha_i^\vee)\in F^\times\) for the value of the bisector datum
  on the simple coroot. The axiom `S.steinbergHom_torusWord` gives
  \(\tilde h_i(a)=(c_0,a)_n\cdot\mathrm{sectionLift}(\alpha_i^\vee(a))\)
  for every \(a\in F^\times\), where \((\,,)_n\) is the Hilbert symbol.
- `rootLift_mul_opposite`: for a simple root \(\alpha_i\) and \(b,c\in F\)
  with \(1+bc=z^n\) for a unit \(z\),
  \[
  \tilde x_i(c)\,\tilde x_{-i}(b)=\tilde x_{-i}(b/w)\cdot
  \mathrm{sectionLift}(\alpha_i^\vee(w))\cdot\tilde x_i(c/w),\qquad w=1+bc.
  \]
  For \(b=0\) both sides are \(\tilde x_i(c)\). Otherwise apply
  `steinbergLift` to the rank-one exchange in the full Steinberg group and
  use `exists_steinbergLift_torusWord`. Since \(w/b=z^n\cdot b^{-1}\) and
  \(\alpha_i^\vee(z^n)\) is an \(n\)-th power, the section is multiplicative
  on this product. The Hilbert symbols cancel because \((c_0,z^n)_n=1\), and the
  remaining central factor cancels.

## Origin

Steinberg, *Lectures on Chevalley Groups* (AMS, 2016), Lemmas 19–20 and
relations (R1)–(R8), printed pp. 22–23, gives the signed Weyl conjugation and
the root and torus relations. Relations (A), (B), and (B′) and Theorem 8,
printed p. 43, give the presentation inputs, including the rank-one
relations. The rank-one exchange here is the \(\mathrm{SL}_2\) product
formula derived from those relations in the rank-one Steinberg group.

Gan and Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), §§3.2–3.3, printed p. 205, describe the
root lifts and the torus cocycle. The identities here use the
`SteinbergTorusCover` axioms and the unique \(n\)-divisibility of the
additive group of \(F\). They supply the lifted rank-one exchange for
the proof of `LocalSplitCover.CoverTopologyStatement`.
[Cover topology proof](LocalSplitCoverTopology.md)
