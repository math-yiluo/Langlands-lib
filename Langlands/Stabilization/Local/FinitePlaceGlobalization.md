# Finite-place globalization after a change of base

`Langlands.Stabilization.Local.FinitePlaceGlobalization.Statement`
combines the field and cohomology constructions in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.9,
pp. 1249–1253, for the proposition in X.7.4, pp. 1233–1234.

Start with a number field \(F\), an algebraic closure \(\Omega\), a
finite place \(p\) over \(\ell\), and a finite Galois extension \(E/F\)
in \(\Omega\). Let \(K/F_p\) be a finite Galois extension of
\(\mathbf Q_\ell\)-fields, with local Weil projection \(r\) to
\(\operatorname{Gal}(K/F_p)\). Use the notation of
`LeviGlobalization.Statement` for the based datum, the twisting
automorphism \(\theta\), the Galois action \(\sigma\) commuting with
\(\theta\), and the Levi subset satisfying `LeviComparison.LeviAction`.
Take a continuous pair \(y\) for the Levi complex over a central
cocycle \(a_0\), as specified by `LeviComparison.Over`.

One can choose a number field \(B\) in the tower \(F\to B\to\Omega\),
a place \(t\mid p\) of \(B\), and a finite Galois subextension
\(N/B\) of \(\Omega\) containing \(E\). There is a unique place of
\(N\) over \(t\). The canonical map \(b:F_p\to B_t\) is a
\(\mathbf Q_\ell\)-isomorphism. There is a topological isomorphism
\(u:W_{B_t}\to W_{F_p}\) induced by \(b\) up to conjugation by an
element of the absolute Galois group of \(F_p\). The formula in Lean
uses `padicFieldAtWeilEquiv` to identify the two presentations of
\(W_{B_t}\) at the same rational prime.

For every `WeilMapSystem` for \(B\) in \(\Omega\) and local Weil
map \(j\) at \(t\), write \(q\) for the projection at \(N\). There
is a surjection
\(\pi:\operatorname{Gal}(N/B)\to\operatorname{Gal}(K/F_p)\)
with \(\pi qj=ru\). Using \(\sigma\pi\) for the global action, there
is a global class \(z\) for the full two-term complex with second term
\(\widehat T/Z(\widehat G)\).

* Its localization along \(j\) has a representative \(x\) with first
  coordinate \(y.f\circ u\) and second coordinate projecting to \(y.b\)
  modulo \(Z(\widehat M)\).
* Its central image has a representative \(a\) satisfying
  \(a(j(w))=a_0(u(w))\) for every \(w\in W_{B_t}\).
* Its character on \(\ker q\) is induced by a complex power of the
  idèle class norm of \(N\) followed by a continuous homomorphism
  \(\mathbf C^\times\to\widehat T/\widehat T^{\widehat\theta,0}\)
  with image fixed by the action and killed by the differential.

The result starts with the local cohomological data at a completion
of the initial number field. The original realization of the group and
twisted space, and the interpretation of the resulting pair as
endoscopic data with a matching rational element, are separate from
this assertion.
