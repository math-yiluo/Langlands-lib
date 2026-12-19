# Comparing the functional equations on $E$ and on $F$

The module `Langlands.Endoscopy.SU21.GammaInductionStrip` (namespace
`Langlands.Endoscopy.SU21.NormInduction`) proves `strip_relation`. This is
the identity on the unitary strip from which
`Langlands.Endoscopy.SU21.gammaInduction` (see `GammaInductionProof.md`)
derives the gamma induction formula. The notation follows `NormFourier.md`.
$\gamma_F(s,\chi)$ is `TateRecovery.tateGamma TF χ ψ dx s` and $\gamma_E(s)$
is `TateRecovery.tateGamma TE (ξ.comp (localNorm TF TE)) (TF.traceCharacter TE ψ) dz s`.

## Auxiliary lemmas

- Character extensions: `characterExtension_of_ne_zero`,
  `characterExtension_zero'`, `characterExtension_inv_char`
  ($\widetilde{\chi^{-1}}=\tilde\chi^{-1}$), `characterExtension_mul_char`
  ($\widetilde{\chi\kappa}=\tilde\chi\tilde\kappa$),
  `characterExtension_inv_arg` ($\tilde\chi(x^{-1})=\tilde\chi(x)^{-1}$),
  `characterExtension_ne_zero` and `characterExtension_sign_mul_self`
  ($\tilde\eta(x)^2=1$ for a sign and $x\neq0$). `sign_inv_eq`: a sign is its own
  inverse.
- `measureReal_normBall_inv`:
  $\mu(B_k(t))=|t|^2\mu(B_k(t^{-1}))$. This is `integral_comp_inv` applied to
  the indicator of $B_k(t^{-1})$. Inversion maps $B_k(t)$ onto $B_k(t^{-1})$
  (`inv_mem_normBall_iff`), and $|y|^{-2}=|t|^2$ on $B_k(t^{-1})$.
- `zeta_const_mul`: $Z(Cg,\chi,s)=C\,Z(g,\chi,s)$.
- `strip_algebra`: the final field computation below.

## The relation

`strip_relation`: let $\psi$ and $dx$, and $\psi_E=\psi\circ\operatorname{Tr}$
and $dz$, be self-dual pairs, and let $\eta$ be the sign of $E/F$. There is a
constant $c$ with the following property. For every unitary character $\xi$ of
$F^\times$, every $s$ with $0<\Re s<1$ and every $t\in F^\times$, put
$u=\gamma_F(s,\xi)$, $v=\gamma_F(s,\xi\eta)$ and $\varepsilon=\tilde\eta(-t)$.
Then
$$\gamma_E(s)\,(v+\varepsilon u)=c\,\eta(-1)\,u\,v\,(v+\varepsilon u).$$

*Proof.* Take $c$ from `fourier_comp_norm` and $r>0$ from `integral_comp_norm`.
Let $k\ge1$ bound the conductors of $\eta$, $\xi$, $\xi\eta$, $\xi^{-1}$ and
$(\xi\eta)^{-1}$. Put $f=\mathbf 1_{B_k(t)}$, $g=\hat f$ (Schwartz–Bruhat by
`scalarFourierClosure`) and $h=\mathbf 1_{B_k(-t^{-1})}$. The test function on
$E$ is $\Phi=g\circ N$ (`comp_norm_mem`). The functional equations come from
`TateRecovery.tateStrip`, on $E$ for $\xi\circ N$ and on $F$ for $\xi$ and
$\xi\eta$. They supply the integrability needed for `zeta_comp_norm`.

The local functional equation on $E$ for $\Phi$ reads
$Z_E(\hat\Phi,(\xi\circ N)^{-1},1-s)=\gamma_E(s)Z_E(\Phi,\xi\circ N,s)$. On
the left, `fourier_comp_norm` gives
$\hat\Phi=c\,\tilde\eta(t)|t|\,\hat h\circ N$. Then `zeta_const_mul` and
`zeta_comp_norm` reduce the left side to $c\,\tilde\eta(t)|t|\,\tfrac r2$ times
$Z_F(\hat h,\xi^{-1},1-s)+Z_F(\hat h,(\xi\eta)^{-1},1-s)$. Here
$\xi^{-1}\eta=(\xi\eta)^{-1}$ because $\eta^{-1}=\eta$. The functional
equations on $F$ turn these into $u\,Z_F(h,\xi,s)$ and $v\,Z_F(h,\xi\eta,s)$,
which `zeta_normBall` evaluates. On the right, `zeta_comp_norm` gives
$\tfrac r2\big(Z_F(g,\xi,s)+Z_F(g,\xi\eta,s)\big)$. The functional equations on
$F$ at $g$ give $u\,Z_F(g,\xi,s)=Z_F(\hat g,\xi^{-1},1-s)$ and similarly for
$v$. Self-duality gives $\hat g=f(-\,\cdot)=\mathbf 1_{B_k(-t)}$
(`neg_mem_normBall_iff`), and these zeta integrals are again given by
`zeta_normBall`.

Write $X=\tilde\xi(-t)$, $T=|t|$, $P=|t|^{-s}$ and $m=\mu(B_k(-t^{-1}))$.
Then `measureReal_normBall_inv` at $-t$ gives $\mu(B_k(-t))=T^2m$. All four
zeta values are explicit:
$Z_F(h,\xi,s)=mX^{-1}TP$, $Z_F(h,\xi\eta,s)=mX^{-1}\varepsilon TP$,
$uZ_F(g,\xi,s)=T^2mX^{-1}P$ and $vZ_F(g,\xi\eta,s)=T^2mX^{-1}\varepsilon P$.
`strip_algebra` combines these with $\varepsilon^2=1$ and
$\tilde\eta(t)\varepsilon=\eta(-1)$. After cancelling the nonzero factor
$\tfrac r2T^2mX^{-1}P$, it yields the relation. Here $m>0$ because the ball is
open, nonempty and compact.
