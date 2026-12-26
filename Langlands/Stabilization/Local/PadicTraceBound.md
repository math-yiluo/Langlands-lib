# Bounds for the two nonarchimedean spectral factors

`Langlands.Stabilization.Local.PadicTraceBound.Statement` extracts the
estimates in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.7.3, pp. 1232–1233, (6) and (8). Here the field is
nonarchimedean of characteristic zero. The test belongs to the domain
of `Twisted.epsilon` in VIII.4.4, pp. 975–977, with the exceptional
classes excluded. The Schwartz assertion in VIII.4.4 (6), p. 978,
uses VIII.1.7 (3)–(4), p. 951, where the traces are tested on tempered
representations. Here the summability assumption is explicit for
every member of the chosen unitary family.

`Unitary` uses the smooth vectors of an admissible representation
of \(M(F)\) with an invariant inner product and a unitary operator
at the origin of the twisted space. The covariance uses the character
in the Levi source. The twisted trace is the finite-rank trace of the
integrated action composed on the right with that operator. It uses
the Haar measure `M.D.dg` and is required to kill the kernel of the
orbital quotient. `Unitary.trace` is the resulting linear form.

For the compact constant term the statement provides a representative
\(\phi\) and a compact open subgroup \(K\) fixing it on both sides.
The same choices work for all the representations and all imaginary
parameters \(s\). In the notation of (6) the bound is
\[
 |I(\tilde\pi,s,\phi)|\le
 \dim(\pi^K)\int_{M(F)}|\phi(m)|\,dm .
\]
`Unitary.compact` uses `Spectral.imaginaryTrace` with the height of the
twisted Levi, origin zero and phase \(\exp(i\,s(H))\) in height
coordinates. A common bound on the fixed-vector dimensions therefore
gives a uniform constant.

For (8) let \(q=\epsilon_{\tilde M}^{\tilde G}(f)\). The almost compact
evaluation is `Schwartz.classSpectralFunction`, the Fourier series of
\(a_\pi(X)=\operatorname{tr}_{\tilde\pi}(q_X)\) over the height image.
For any family in which the sequences \((|a_\pi(X)|)_X\) form a finite
set and each is summable, there is a nonnegative common bound for all
these evaluations, uniformly in \(s\). This formulation allows zero
profiles and changes of unitary normalization. The finiteness argument
using elliptic representations and central characters on p. 1233,
the Schwartz estimates and uniform admissibility are separate inputs
to the application.
