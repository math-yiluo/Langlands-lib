# Change of frame for an adelic bilinear form

Write \(R=\mathbb A_f^p\). An action of a commutative rational algebra
\(S\) by \(R\)-linear endomorphisms of \(M\) extends by scalar multiplication
to `action` of \(R\otimes_{\mathbb Q}S\). A tensor unit \(z\) acts through
an equivalence `reframe` with inverse given by the inverse unit. Any
\(R\)-linear operator commuting with the action of \(S\) still commutes
with this equivalence, by tensor induction.

Suppose the adjoint of the action of \(t\) for an \(R\)-bilinear form
\(B\) is the action of \(\sigma(t)\) for a rational algebra endomorphism
\(\sigma\) of \(S\). Tensor induction extends this adjoint identity.
If the component at a place \(w\) of \(s(1\otimes a)\sigma(z)z\) is
\(1\otimes b\), `reframe_pairing` gives
\[
 B(x,by)_w=s_w B(zx,azy)_w.
\]
Indeed evaluation of any \(R\)-linear functional on the tensor product
at \(w\) factors through the component map by extension of scalars. Apply
this to \(u\mapsto B(x,uy)\), commute the tensor factors in the product
and move the adjoint across the pairing.

This is the linear algebra used to transport the local forms after the
polarization change in Kottwitz, *Points on some Shimura varieties over
finite fields*, JAMS 5 (1992), proof of Lemma 18.1, pp. 439–440.

Source `kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
