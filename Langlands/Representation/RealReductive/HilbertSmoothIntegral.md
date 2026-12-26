# Integrals of continuous families of smooth vectors

Let $\pi$ be a unitary Hilbert representation of a real reductive group with Lie algebra
$\mathfrak g$. `HilbertSmooth R π` is its space of smooth vectors. It carries the topology
induced by the word derivatives `derivative R π w` $=d_w$, for words $w$ in $\mathfrak g$
(module `HilbertSmoothTopology`). This module integrates continuous families of smooth vectors
against continuous, compactly supported real weights. It shows that a functional continuous
on smooth vectors commutes with such integrals. These are the standard facts that integrals
of continuous families of smooth vectors are smooth, and that continuous functionals on the
Fréchet space of smooth vectors pass through them.

Throughout, $Z$ is a second countable space with an opens-measurable structure, $\mu$ is
finite on compact sets, $\gamma\colon Z\to$ `HilbertSmooth R π` is continuous, and
$b\colon Z\to\mathbb R$ is continuous with compact support.

## Results

- `derivative_nil`, `derivative_eq_iterated` and `hasLieDerivativeFrechet_derivative` unfold
  the word derivatives. $d_{[\,]}$ is the underlying vector, $d_w$ is the iterated Lie
  derivative, and $d_{X::w}$ is the Lie derivative of $d_w$ along $X$.
- `exists_integral`: some smooth vector $u$ satisfies
  $d_w u=\int_Z b(z)\,d_w\gamma(z)\,d\mu(z)$ for every word $w$. Put
  $y_w=\int b\,d_w\gamma$. By `mem_range_coordinates`, $(y_w)_w$ is the family of word
  derivatives of a smooth vector as soon as $y_{X::w}$ is the derivative at $t=0$ of
  $\pi(\exp tX)\,y_w$. Since $\pi(\exp tX)$ is a bounded operator,
  $\pi(\exp tX)\,y_w=\int b(z)\,\pi(\exp tX)\,d_w\gamma(z)\,d\mu$. Differentiation under the
  integral sign applies because, by unitarity, the derivative
  $b(z)\,\pi(\exp tX)\,d_{X::w}\gamma(z)$ has norm $\|b(z)\,d_{X::w}\gamma(z)\|$, which is
  integrable.
- `exists_factor`: let $\omega$ be a linear functional with
  `IsContinuousOnSmoothVectorsFrechet R π.toFrechet (ω.comp (smoothVectorsFrechet R π.toFrechet).subtype)`.
  Then a finite set $T$ of words and a continuous linear functional $l$ on $\pi^T$ satisfy
  $\omega(d_{[\,]}x)=l\bigl((d_w x)_{w\in T}\bigr)$ for every smooth $x$. The hypothesis bounds
  $|\omega(x)|$ by a constant times $\sum_{w\in T}p(d_w x)$ for a continuous seminorm $p$,
  hence by $K\,\|(d_w x)_{w\in T}\|$. So $\omega$ factors through the range of
  $x\mapsto(d_w x)_{w\in T}$ by a bounded functional, which Hahn–Banach
  (`exists_extension_norm_eq`) extends to $\pi^T$.
- `integral_comm`:
  $\omega\bigl(\int_Z b(z)\,d_{[\,]}\gamma(z)\,d\mu\bigr)=\int_Z b(z)\,\omega(d_{[\,]}\gamma(z))\,d\mu$.
  Take $u$ from `exists_integral` and $(T,l)$ from `exists_factor`. Then
  $\omega(\int b\,d_{[\,]}\gamma)=\omega(d_{[\,]}u)=l((d_w u)_{w\in T})
  =l(\int b\,(d_w\gamma)_{w\in T})$. The continuous linear map $l$ commutes with the
  Bochner integral.
