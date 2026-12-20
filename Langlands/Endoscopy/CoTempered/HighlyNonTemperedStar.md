# Highly non-tempered realizations of star data

This module attaches the data of Definition 6.4.1 of H. Atobe, W. T. Gan,
A. Ichino, T. Kaletha, A. Mínguez and S. W. Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, p. 109, to
star data `D : StarData` (module `Langlands.Endoscopy.CoTempered.StarEquation`).
The notions of standard modules and of highly non-tempered representations are
those of the module `Langlands.Endoscopy.CoTempered.HighlyNonTempered`.

## Transport of heads

`HasHead.of_equiv` says that an isomorphism of representations
`e : σ.Equiv σ'` carries a unique irreducible quotient $\pi$ of `σ` to one of
`σ'`. The surjection onto $\pi$ is composed with `e.symm`. A surjection `t` of
`σ'` onto an irreducible smooth representation gives the surjection `t ∘ e` of
`σ`, whose kernel is that of the given surjection onto $\pi$; applying `e.symm`
identifies the two kernels on `σ'`.

## The realization

In the star data, `D.ambient` is a class $\pi$ included as a direct summand of
the induction `D.I` (the fields `D.incl` and `D.retract`),
`D.inducing` is the class $\pi_0$ that is induced, `D.residual` is a tempered
class $\tau$, `D.std` is a selected induction whose unique irreducible quotient
is $\pi$ (the field `D.head`), and `D.factors.a`, `D.factors.b` are the lengths
of $\psi_{\rm GL}=\rho\boxtimes S_a\boxtimes S_b$.

`HNTRealization D S ρ` consists of:

- `m₀`, `K₀`, `τ₀` and `standard₀`: the standard module
  $I(\mathfrak m_0)\rtimes\tau_0$ of $\pi_0$ (`StandardModules.IsStandardModule`);
- `tempered`: the class of `D.residual` is an allowed tempered representation
  of Definition 6.4.1 (`StandardModules.HNTTempered`): $\tau=\tau_0$ if $b$ is
  even ($\kappa=\tfrac12$), and $\tau\hookrightarrow\Delta([-\alpha,\alpha]_\rho)\rtimes\tau_0$
  if $b$ is odd ($\kappa=1$);
- `induced` and `antitone`: a standard parabolic subgroup of the group of
  `D.ambient` with Levi $\mathrm{GL}\times\dots\times\mathrm{GL}\times K$, $K$ the
  group of `D.residual`, for an enumeration of
  $\mathfrak m=\mathfrak m_0+2[-\alpha+\beta,\alpha+\beta]_\rho+\dots+2[-\alpha+\kappa,\alpha+\kappa]_\rho$
  (`m₀.hnt ρ a b`) by non-increasing midpoints;
- `equiv`: an isomorphism of representations from `D.std` to the actual
  induction $I(\mathfrak m)\rtimes\tau$ along this parabolic subgroup.

The segment labels `ρ : Λ` and the representations $\Delta([x,y]_\rho)$ come
from the structure `S : StandardModules Λ`. The label `ρ` and the cuspidal
datum of `D.factors` are not linked in Lean.

`HNTRealization.isStandardModule` proves that $I(\mathfrak m)\rtimes\tau$ is
the standard module of $\pi$: the midpoints of $\mathfrak m$ are positive
(`HalfMultisegment.Positive.hnt`), $\tau$ is tempered, and the head `D.head` of
`D.std` is carried to $I(\mathfrak m)\rtimes\tau$ by `HasHead.of_equiv`.
`HNTRealization.isHighlyNonTempered` concludes that $\pi$ is highly
non-tempered with respect to $I(\mathfrak m_0)\rtimes\tau_0$ in the sense of
Definition 6.4.1.
