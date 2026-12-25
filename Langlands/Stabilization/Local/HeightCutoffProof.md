# Recovering height slices from a twisted trace

`Langlands.Stabilization.Local.Spectral.heightCutoff` proves
`HeightCutoffStatement` of `Langlands.Stabilization.Local.HeightCutoff`, with
the same universe parameters. The proof uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Source

The source is C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, Progress in Mathematics 317, Birkhäuser, 2016.

- The first conjunct is the Fourier coefficient identity VIII.1.7 (1),
  printed p. 951 (PDF p. 391): the coefficient
  $\int I(\tilde\pi_{\tilde\lambda},\phi)e^{-\langle\tilde\lambda,X\rangle}d\lambda$
  equals $I(\tilde\pi,(1_X\circ\tilde H_{\tilde G})\phi)$. The finite
  expansion VIII.1.7 (2) on the same page is the identity used in the proof
  below.
- The second conjunct is the Fourier step in the proof of VIII.1.4 (5),
  printed p. 943 (PDF p. 383). There, support of a test function at the
  single height $Y$ is tested by the identity
  $I(\tilde\sigma_{\tilde\mu},\cdot)=e^{\langle\tilde\mu,Y\rangle}I(\tilde\sigma,\cdot)$
  for every imaginary $\tilde\mu$.

The Lean statement concerns one twisted trace $D$ at a time, as explained in
`HeightCutoff.md`.

## Notation

As in `HeightCutoff.md`, $L(g)=o+H(g)$ is the height in the chart with origin
$o$, $e_x(\mu)=\exp(i\mu(x))$ is `phase x μ`, $D$ is the twisted distribution
of $(\rho,A)$ and $T(\mu)$ is `imaginaryTrace` evaluated at $f$. Write
$1_{L=x}$ for the indicator of the fibre of $L$ over $x$ and
$C(x)=D(1_{L=x}f)$.

## The Lean proof

1. **The twist as a multiplier** (`imaginaryTrace_eq_heightMultiply`). For
   every $\mu$, $T(\mu)=D\bigl((e_\bullet(\mu)\circ L)f\bigr)$. The twisted
   distribution is linear in the operator (`BaseChange.twistedDistribution_smul`),
   which removes the scalar $e_o(\mu)$. Twisting $\rho$ by a character with
   open kernel amounts to multiplying the test function by that character
   (`BaseChange.twistedDistribution_twist_eq_comp`). The kernel of
   `heightCharacter` is open because the height is locally constant. Finally
   $e_o(\mu)e_{H(g)}(\mu)=e_{o+H(g)}(\mu)$.

2. **A finite expansion** (`heightMultiply_expansion`). Given $y$, there is a
   finite set $S\ni y$ with
   $$
     (b\circ L)f=\sum_{x\in S}b(x)\,1_{L=x}f\qquad\text{for every }b:\Lambda\to\mathbf C.
   $$
   The topological support of $f$ is compact and $L$ is locally constant, so
   $L$ takes finitely many values on it; $S$ is this image with $y$ adjoined.
   The identity is checked pointwise. Applying the linear map $D$ gives
   $D((b\circ L)f)=\sum_{x\in S}b(x)C(x)$, the analogue of VIII.1.7 (2).

3. **Recovery** (first conjunct). Take $b=e_\bullet(\mu)$ in step 2 and use
   step 1: $T(\mu)=\sum_{x\in S}e_x(\mu)C(x)$. Multiply by $e_{-y}(\mu)$ and
   combine the phases with `phase_sub_height`. Each phase is continuous
   (`phase_continuous`) on the torus, which is compact for a full lattice
   (`FullLattice.compact`), so each term is integrable and the finite sum is
   integrated termwise. By `integral_phase`, for a Haar probability measure
   $\int e_{x-y}\,d\sigma$ is $1$ if $x=y$ and $0$ otherwise. Since $y\in S$,
   the integral is $C(y)$.

4. **The multiplier criterion** (second conjunct). Suppose
   $T(\mu)=e_y(\mu)D(f)$ for every $\mu$. Recovery at $x$ gives
   $C(x)=\int e_{-x}(\mu)e_y(\mu)D(f)\,d\sigma=1_{x=y}D(f)$. Substituting this
   in the expansion of step 2 for the given $y$ yields
   $D((b\circ L)f)=b(y)D(f)$. Conversely, evaluate the multiplier formula at
   $b=e_\bullet(\mu)$ and use step 1.

The argument uses neither temperedness of $\rho$ nor an intertwining property
of $A$.

## Dependencies

`FullLattice.compact`, `phase_continuous` and `integral_phase` are proved in
`Langlands.Stabilization.Local.SpectralMeasureProof`.
`BaseChange.twistedDistribution_smul` is in
`Langlands.BaseChange.TwistedCharacter.Basic` and
`BaseChange.twistedDistribution_twist_eq_comp` in
`Langlands.BaseChange.TwistedCharacter.TwistRegularity`.
