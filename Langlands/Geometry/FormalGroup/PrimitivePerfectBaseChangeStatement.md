# Perfect extensions and primitive Witt covectors

Let \(k\to K\) be any extension of perfect fields of characteristic \(p>0\).
For a finite commutative \(p\)-group scheme \(T/k\), write \(M_k(T)\) for
`ofGroupScheme p k T.G`, the primitive full Witt covectors of its affine
coordinate algebra. This includes groups with nonreduced coordinate algebra
and allows covectors with an infinite nilpotent tail.

`PrimitivePerfectBaseChangeStatement` asserts the existence of a family of
\(W(K)\)-linear equivalences
\[
 e_T: W(K)\otimes_{W(k)} M_k(T) \longrightarrow M_K(T_K).
\]
The scalar homomorphism is the Witt lift of the given field map. On
\(1\otimes x\), the equivalence intertwines Frobenius and Verschiebung.
These equations specify compatibility on generators for the respective
Frobenius and inverse Frobenius twists. For every \(f:T\to U\) the equation
\(e_T(1\otimes f^*x)=f_K^* e_U(1\otimes x)\) uses pullback of primitive
covectors along the actual base change of \(f\). The proposition specifies
these compatibilities existentially and makes no choice of a formula for
\(e_T\).

Demazure, *Lectures on p-divisible groups*, III, §7, Theorem (a),(d),
printed p. 69 (`demazure-1972-lectures-p-divisible-groups`, SHA-256
`a544b44de0ce21e985376585182b94f61c862718c4c78e4f3aedf2d337ad3b85`),
states the functorial isomorphism for perfect extensions in the opposite
orientation. The formulation here uses the natural identification of the
finite-group functors in Fontaine, *Groupes p-divisibles sur les corps locaux*,
III, §5, Corollary 3 to Proposition 5.3, printed pp. 160–161, and the
primitive equation of III, §1.2, pp. 125–126
(`fontaine-1977-groupes-p-divisibles`, SHA-256
`72f60fd449eb18610d105d807e7cd21b596b7035fa99ae0743b1775f266202c8`).
Fontaine III, §2.2, Proposition 2.2(i), pp. 134–135, gives the natural
map in this orientation and the scalar twists for finite extensions.
