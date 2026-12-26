# Realizing a Weyl action by an integral Frobenius coboundary

The module proves [`DiagramWeylLangStatement`](DiagramWeylLang.md) as the
theorem `diagramWeylLang`. It applies the reduction
`diagramWeylLang_of_periodic` of
[`DiagramWeylLangReduction`](DiagramWeylLangReduction.md) to the transport
and periodicity theorems below.

- `diagramIntegralTransport`, the proof of
  [`DiagramIntegralTransportStatement`](DiagramIntegralTransport.md) in
  [`DiagramIntegralTransportProof`](DiagramIntegralTransportProof.md). It gives
  integral transporters between the tori of an unramified diagram realizing a
  prescribed geometric conjugation.
- `diagramWeylPeriodic`, the proof of
  [`DiagramWeylPeriodicStatement`](DiagramWeylPeriodic.md) in
  [`DiagramWeylPeriodicProof`](DiagramWeylPeriodicProof.md). It says that the
  conjugation of an unramified integral point normalizing a torus is also
  induced by an unramified integral point whose inverse has a periodic
  Frobenius defect.

The reduction combines these with the Lang equation for `diagramFrobenius` on
the unramified integral points of a reductive model
(`DiagramWeylLangReduction.exists_coboundary_of_periodicDefect`). That equation
writes an unramified integral point $a$ with periodic defect as
$(\sigma\cdot b)^{-1}b$ with $b$ unramified integral. Taking the same torus
in both slots of the transport theorem gives an integral normalizer inducing
the prescribed action. Periodicity gives a representative $c$ with the same
action and with $a=c^{-1}$ of periodic defect. The Lang equation then gives
$c=b^{-1}\sigma(b)$. Thus $g=b^{-1}$ is integral and $g\sigma(g)^{-1}=c$.
