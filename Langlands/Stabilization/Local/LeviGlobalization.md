# A global twisted class and a prescribed local central cocycle

`Langlands.Stabilization.Local.LeviGlobalization.Statement` isolates the
finite-place cohomological construction for the proposition of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.4, pp. 1233–1234. It combines the comparison of the two
complexes and the extension of the twisted and central classes in X.9,
pp. 1251–1253. The fields and Weil groups here are in `Type`, as in
`Endoscopy.MW.centralCocycles`.

Let \(p\) be a finite place of a number field \(F\), and let
\(K/F_p\) be a finite Galois extension of \(p\)-adic fields with
specified embedding of the base. Write \(r\) for the local Weil
projection onto \(\operatorname{Gal}(K/F_p)\). Fix the based datum
\(D\), twisting automorphism \(\theta\), Galois action \(\sigma\)
commuting with it, and Levi subset \(I\) satisfying
`LeviComparison.LeviAction`. Take a continuous cocycle \(y\) for
\[
 \widehat T/\widehat T^{\widehat\theta,0}
 \longrightarrow \widehat T/Z(\widehat M)
\]
over the central cocycle \(a_0\) in the sense of `LeviComparison.Over`.

One can choose a finite \(E_0/K\), abelian over \(K\) and Galois over
\(F_p\), and a continuous homomorphism \(\phi\) from \(\mathbf C^\times\)
into the fixed part of the kernel of the differential for the **full**
complex with second term \(\widehat T/Z(\widehat G)\).

Now suppose a finite Galois extension \(E/F\) has just one place \(v\)
above \(p\). Require embeddings \(K\to E_v\) over \(F_p\) and
\(E_0\to E_v\) over \(K\). For a global `WeilMapSystem` and a local
Weil map \(j\) at \(p\), let \(q\) be the global projection at \(E\).
There is a surjection
\(\pi:\operatorname{Gal}(E/F)\to\operatorname{Gal}(K/F_p)\) with
\(\pi qj=r\). Use the action \(\sigma\pi\) on the full complex.
There are a global two-term class \(z\) and a global central cocycle
\(a\) with the following properties.

* The restriction character of \(z\) on \(\ker q\) comes from a power
  of the idèle class norm of \(E\) followed by \(\phi\).
* The localization of \(z\) has a representative \(x\) whose first
  coordinate equals that of \(y\) and whose second projects to that
  of \(y\) under `LeviComparison.down`.
* The central image of \(z\) is the class of \(a\), and
  \(a(j(w))=a_0(w)\) for every local Weil element \(w\).

The last equality is at the level of cocycles. These conclusions use
the indicated field realization and local Weil map as inputs. The
identification of the pairs with endoscopic data and matching rational
elements belongs to the geometric part of the globalization argument.
