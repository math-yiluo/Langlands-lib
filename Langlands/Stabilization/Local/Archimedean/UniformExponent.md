# One exponent for all derivatives

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.8.2,
printed pp. 1114–1115 (source `moeglin-waldspurger-2016-twisted-stabilization-2`).

## The source

The proposition of IX.8.2 (printed p. 1112) is local. Let
\(\mathbf f\in I(K\tilde G(\mathbb R),\omega)\otimes\mathrm{Mes}(G(\mathbb R))\) and let \(\eta\) be a
semisimple element of \(\tilde M(\mathbb R)\). Then there are a neighbourhood \(\tilde U\) of \(\eta\)
in \(\tilde M(\mathbb R)\) and a cuspidal function
\(\phi\in I_{cusp}(\tilde M(\mathbb R),\omega)\otimes\mathrm{Mes}(M(\mathbb R))\) such that
\(I^{\tilde M}(\gamma,\phi)=I^{K\tilde G,\mathcal E}_{K\tilde M}(\gamma,\mathbf f)-I^{K\tilde G}_{K\tilde M}(\gamma,\mathbf f)\)
for every \(\gamma\) supported on elements of \(\tilde U\) that are strongly regular in \(\tilde G\). Both
\(\tilde U\) and \(\phi\) may depend on \(\mathbf f\) and \(\eta\). The map \(\epsilon_{K\tilde M}\) itself
is defined afterwards, in IX.8.3 (printed pp. 1116–1117), for \(K\)-finite inputs. This file
concerns only a step in the proof of the local proposition.

In that proof MW fix Haar measures \(dm\) on \(M(\mathbb R)\), \(dg\) on \(G(\mathbb R)\) and \(dt\)
on \(T^{\theta,0}(\mathbb R)\), and write \(\mathbf f=f\otimes dg\). They take a maximal twisted torus
\(\tilde T\) of \(\tilde M\) with \(\eta\in\tilde T(\mathbb R)\), and use the orbital integrals formed
with \(dt\) to define, almost everywhere on \(\tilde T(\mathbb R)\),
\[
\varphi_{f,\tilde T}(\gamma)=I^{K\tilde G,\mathcal E}_{K\tilde M}(\gamma,\omega,f)
-I^{K\tilde G}_{K\tilde M}(\gamma,\omega,f).
\]
The step treated here occurs when \(\tilde T\) is elliptic in \(\tilde M\). Let
\(\mathfrak t_3(\mathbb R)\) be the set of \(X\in\mathfrak t^\theta(\mathbb R)\) annihilated by
no root of \(G_\eta\) and fixed by no nontrivial element of the finite group \(W\) of IX.8.2; for
\(X\in\mathfrak t_3(\mathbb R)\) near \(0\) the element \(\exp(X)\eta\) is strongly regular. On a
neighbourhood \(u\) of \(0\) MW establish:

* (5), from IX.3.2 (4) and Lemma IX.3.4: for every \(U\in\mathrm{Sym}(\mathfrak t^\theta)\) there
  is an integer \(N\) and, for every \(f\), a \(c>0\) with
  \(|\partial_U\varphi_{f,\tilde T}(\exp(X)\eta)|\le c\,D^{G_\eta}(X)^{-N}\) for all
  \(X\in\mathfrak t_3(\mathbb R)\cap u\);
* (6), from Proposition IX.2.5 and the induction hypotheses:
  \(\varphi_{zf,\tilde T}(\exp(X)\eta)=\partial_{z_{T^{\theta,0}}}\varphi_{f,\tilde T}(\exp(X)\eta)\)
  for \(z\in Z(G)\) and \(X\in\mathfrak t_3(\mathbb R)\), where \(z\mapsto z_{T^{\theta,0}}\) is the
  Harish-Chandra homomorphism \(Z(G)\to\mathrm{Sym}(\mathfrak t^\theta)\).

The algebra \(\mathrm{Sym}(\mathfrak t^\theta)\) is of finite type as a module over the image of the
Harish-Chandra homomorphism, so there are \(U_1,\dots,U_k\) such that every \(U\) can be written
\(U=\sum_i U_i\,z_{i,T^{\theta,0}}\) with \(z_i\in Z(G)\). Then
\(\partial_U\varphi_{f,\tilde T}=\sum_i\partial_{U_i}\varphi_{z_if,\tilde T}\), and an upper bound
\(N\) of the integers \(N_i\) that (5) attaches to the \(U_i\) serves for every \(U\) and every
\(f\). This uniform exponent is the hypothesis of Lemma IX.8.1. Applied to it, the lemma gives that
every \(\partial_U\varphi_{f,\tilde T}(\exp(X)\eta)\) is bounded on \(\mathfrak t_3(\mathbb R)\cap u\).
MW then combine this bound with assertion (4) of IX.8.2, the smooth extension of
\(\Delta_\eta\varphi_{f,\tilde T}\) to \(\Omega\cap u\), to obtain (7). Here \(\Omega\) is a connected
component of the set where no root of \(G_\eta\) outside \(M_\eta\) vanishes, and (7) is the
boundedness of the derivatives on \(\Omega\cap u\).

## The module

The module works in the coordinates of `Langlands.Stabilization.Local.Archimedean.DiscriminantBound`:
\(X\) ranges over a finite-dimensional real normed space `E` standing for
\(\mathfrak t^\theta(\mathbb R)\), `R` is a finite set of roots (\(\mathbb R\)-linear forms
\(E\to\mathbb C\)) standing for the roots of \(G_\eta\), the set `u` is bounded, `reg` stands for
\(\mathfrak t_3(\mathbb R)\), and `IsBoundedWithExponent u reg R N g` says that
\(\|g(X)\|\,D_R(X)^N\) is bounded on \(u\cap\mathrm{reg}\).

`UniformExponentStatement` takes the following data and hypotheses.

* A ring `A`, standing for \(\mathrm{Sym}(\mathfrak t^\theta)\), and an additive map
  `act : A →+ ((E → ℂ) → (E → ℂ))`, standing for \(U\mapsto\partial_U\). On \(u\cap\mathrm{reg}\),
  `act (U * V)` agrees with `act U ∘ act V`, and `act U φ` depends only on the values of `φ`
  there. Constant-coefficient differential operators on an open set `u ∩ reg` satisfy this when
  `act U φ` is taken to be \(\partial_U\varphi\) for `φ` smooth on `u ∩ reg` and `0` otherwise.
* A map `hc : Zc → A`, standing for the Harish-Chandra homomorphism on \(Z(G)\), and elements
  `Us : Fin k → A` such that every `U` is `∑ i, Us i * hc (zs i)` for some `zs : Fin k → Zc`.
* A type `F` of test functions with an action `zact : Zc → F → F` (\(f\mapsto zf\)) and a map
  `φ : F → E → ℂ` (\(f\mapsto\varphi_{f,\tilde T}(\exp(\cdot)\eta)\)) with
  `φ (zact z f) = act (hc z) (φ f)` on `u ∩ reg`. This is (6).
* For every `U` an exponent `N` with `IsBoundedWithExponent u reg R N (act U (φ f))` for every
  `f`. This is (5).

The conclusion is one exponent `N` with `IsBoundedWithExponent u reg R N (act U (φ f))` for every
`U` and every `f`, each with its own constant.

The deduction uses that `u` is bounded: the discriminant \(D_R\) is then bounded on `u`, so a bound
with exponent \(N_i\) gives one with every larger exponent.

## Scope

The file defines neither the functions \(\varphi_{f,\tilde T}\), the Harish-Chandra homomorphism
nor the operators \(\partial_U\). It does not prove (5) or (6), which are hypotheses here, nor
the finite generation of \(\mathrm{Sym}(\mathfrak t^\theta)\) over the image of the Harish-Chandra
homomorphism, which is the hypothesis on `Us`. It does not state the bound on
\(\mathfrak t_3(\mathbb R)\cap u\), the boundedness (7), the smoothness assertions (3), (4) and (8),
or the proposition of IX.8.2. Lemma IX.8.1, which turns the uniform exponent into boundedness on
\(\mathfrak t_3(\mathbb R)\cap u\), is the statement `SingularDerivativeBoundStatement` of the module
`Langlands.Stabilization.Local.Archimedean.SingularDerivativeBound`. The file states the
deduction of the uniform exponent and does not prove it.
