# The rational multiplicity of an adelic Lie orbit

Let $G$ be connected reductive over a number field $k$. In the geometric
orbit of $X\in\mathfrak g(k)$, let $a$ be an adelic orbit meeting the
rational locus. Choose any rational class $c$ above $a$. Suppose the
centralizer of its representative `classVector` is represented by a
torus $i:T\to G$.

`LieHasseStatement` asserts finiteness of `rationalFibre X a` and gives
the existence of bijections with both of the following sets.

* `ShaOne.Relative i` consists of continuous $H^1(k,T)$ classes trivial
  over the geometric adeles and neutral after mapping to $H^1(k,G)$.
* `NumberFieldHasseKernel.Relative i` is the inverse image of the
  distinguished point under $\ker^1(k,T)\to\ker^1(k,G)$ in the torsor
  model with triviality tested at all completions.

Thus the natural number multiplying the orbital integral in
[AdelicPoisson](AdelicPoisson.md) counts a finite relative Hasse kernel.
The statement applies even when the integral vanishes. It does not assert
that every adelic orbit in the geometric class has a rational lift.

This is a derived step in the expansion of Waldspurger, *Le lemme
fondamental implique le transfert* (1997), §10.9, p. 224. Changing the
base to the representative of $c$ reduces the fibre condition to adelic
triviality of a transporter cocycle. `ShaOne.relativeHasseEquiv` compares
the two models for the resulting kernel. Finiteness follows from
`HasseFinite.finite_torus_hasseKernel`.
