# Weighted trace on a parabolic refinement

`RefinementTraceStatement` treats one summand in the descent of weighted
characters in Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. I, V.1.2, p. 471. This derived result uses the
normalized twisted constant term of Waldspurger, *La formule des traces
locale tordue*, §5.4, p. 125, and the Iwasawa measure convention of
Mœglin and Waldspurger, vol. I, I.3.1, p. 56.

Let \(G\) be a real reductive group of inner type, \(P\) a parabolic
pair with Levi \(M\), and \(Q\) a parabolic pair in its zero Levi.
Let \(\tau=I_Q(\sigma,\nu_Q)\) be unitary on a separable Hilbert space
\(Z\). Let \(\pi\) be the direct induction on the refinement with the
coefficient and parameter corresponding to outer induction by \(P,\nu\).
Write \(j\) for the refinement isometry followed by inclusion into
\(L^2(K,Z)\) for the maximal compact subgroup \(K\).

Use a topological twisted space for \(G\) and a twisted Levi chart with
the given inclusions of \(M\), the radical and \(K\). Fix a Levi point
\(y\) with ambient image \(\delta\). Assume that some positive power of
its action on the radical is conjugation by an element of the zero Levi
and that the action of \(\delta\) restricts to the indicated topological
automorphism of the zero Levi. Take a continuous unitary character
\(\psi_0\), a twisted action \(b\) on \(\pi\), and a linear isometric
automorphism \(V\) of \(Z\) satisfying `CompatibleInductionTwist`.
Assume the `TransformsSections` identities for \(V\) and \(b(\delta)\)
with a common coefficient operator on the space of \(\sigma\).

Use the indicated Haar measures on the zero group of the zero Levi,
split slice, radical, zero group of \(G\), split component and \(G\).
The product of the first two in Levi slice coordinates, times the Haar
measure of the split component, pushes forward by the multiplication
isomorphism to Haar measure \(dm\) on \(M\). For a twisted function
\(\varphi\) whose pullback \(f(g)=\varphi(g\delta)\) is smooth of
compact support, set \(A=\pi(f)b(\delta)\) and
\[
 \Lambda_x(m)=e^{\nu(H_P(m))}\varphi_P(my)\tau(m^0)Vx.
\]
Here \(m^0\) is the zero Levi part, \(H_P\) is `splitCoord`, and
\(\varphi_P\) uses \(dg,dm,\psi_0\). This vector function is absolutely
integrable for every \(x\in Z\).

Let \(H_i\) be finite-dimensional subspaces of a common subspace of the
space of \(\pi\), with inclusions \(e_i\) and bounded maps \(\ell_i\)
into them from the whole space. Assume the trace expansion
\(\operatorname{tr}(S)=\sum_i\operatorname{tr}(\ell_i S e_i)\) for
every trace-class \(S\). Let \(M_i\) on \(H_i\) act fibrewise through
a closed weight \(W:D\to Z\) via \(j\). If a trace-class operator
\(T\) satisfies \(\ell_i T=M_i\ell_i A\) for all \(i\), then
\(\int_M\Lambda_x\,dm\) lies in \(D\) for every \(x\), and
\[
 Bx=W\left(\int_M\Lambda_x\,dm\right)
 \quad\text{defines a trace-class operator with}\quad
 \operatorname{tr}(T)=\operatorname{tr}(B)
 =\sum_i\operatorname{tr}(M_i\ell_i A e_i).
\]
Both sums are unordered. No compact-finiteness condition is imposed on
\(f\), and the result assumes no trace formula on \(Z\).
