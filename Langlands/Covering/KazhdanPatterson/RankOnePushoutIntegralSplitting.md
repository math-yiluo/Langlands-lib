# Splitting the rank-one Steinberg pushout over the integral points of SL₂

This module splits the special linear Steinberg pushout `steinbergPushoutCocycle hc ρ` of rank
one, the central extension of \(\mathrm{SL}_2(F)\) obtained by pushing the Steinberg extension
\(\mathrm{St}_2(F)\to\mathrm{SL}_2(F)\) along a homomorphism \(\rho\) on its kernel, over the
integral points \(\mathrm{SL}_2(\mathcal O)\), when \(\rho\) is given on torus defects by a symbol to
which Kubota's splitting applies. It is the rank-one case of the splitting of the local
Kazhdan–Patterson cover over the integral points at the places prime to \(n\) (D. Kazhdan and
S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), Proposition 0.1.2, source ID
`kazhdan-patterson-1984-metaplectic-forms`), proved here through Kubota's cover.

## Declarations

- `rankOneKernelCharacter_ext`: two homomorphisms on the kernel of the Steinberg projection of
  \(\mathrm{SL}_2\) agreeing on the torus defects \(h(a)h(b)h(ab)^{-1}\) at the simple root are
  equal, since these defects generate the kernel (Matsumoto's theorem in rank one,
  `typeARankOneMatsumotoKernel`).
- `kubotaKernelCharacter s`: the coefficient of the lift `kubotaSteinbergLift s` of the Steinberg
  group to Kubota's cover `KubotaCover s`, restricted to the kernel of the projection; it sends the
  torus defect at \((a,b)\) to \(s(a,b)^{-1}\) (`kubotaKernelCharacter_defect`, from
  `kubotaSteinbergLift_torusDefect`). Hence it equals every \(\rho\) with the same values on the
  defects (`kubotaKernelCharacter_eq`).
- `kubotaPushoutCorrection s g`: the coefficient of the lift to Kubota's cover of the chosen
  section of the Steinberg projection used by `steinbergPushoutCocycle`.
- `steinbergPushoutCocycle_mul_kubotaPushoutCorrection`: if \(\rho\) sends the torus defect at
  \((a,b)\) to \(s(a,b)^{-1}\), then \(\sigma_P(g,h)\,c(gh)=c(g)\,c(h)\,a(g,h)\), where
  \(\sigma_P\) is the factor set of the pushout, \(c\) is `kubotaPushoutCorrection s` and \(a\) is
  Kubota's factor set `kubotaFactor s`. With \(S\) the chosen section, \(k\,S(gh)=S(g)S(h)\) for the
  element \(k\) of the kernel of the Steinberg projection with \(\sigma_P(g,h)=\rho(k)\). Applying
  the homomorphism `kubotaSteinbergLift s` and comparing coefficients gives the relation, since the
  lift acts on the kernel by `kubotaKernelCharacter s`, which is \(\rho\).
- **`rankOnePushoutIntegralSplitting s val hc ρ hρ hO hU hP`**: for a valuation `val` with
  \(\mathcal O=\{y:\mathrm{val}(y)\le1\}\) (`hO`) and a symbol \(s\) trivial on pairs of units
  (`hU`) and on principal units in its first argument (`hP`), the homomorphism
  \[
  g\mapsto\bigl(\kappa(g)\,c(g)^{-1},\,g\bigr),\qquad \mathrm{SL}_2(\mathcal O)\to
  \text{the extension of } \texttt{steinbergPushoutCocycle hc ρ},
  \]
  where \(\kappa\) is Kubota's correction `kubotaIntegralCorrection val s` (module
  `Langlands.Covering.BrylinskiDeligne.KubotaIntegralSplitting`) and \(c\) is
  `kubotaPushoutCorrection s`. Multiplicativity combines `kubotaIntegralCorrection_mul` with the
  comparison of factor sets above. `rankOnePushoutIntegralSplitting_right` records that it is a
  section of the projection.
