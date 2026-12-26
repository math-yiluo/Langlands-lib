# Simultaneous comparison in a central eigenspace

`AllComparisonTransfers` imposes [both orbital equations](CharacterOrbits.md)
for every non-norm representative, every family of compatible quotient measures,
all continuous auxiliary twists and all continuous χ-data with inverse restriction.
The inputs on the cover and the auxiliary extension are prescribed independently.
Only their values over regular points enter these equations.

## Image criterion

Take a family of nonsquares \(d_i\) in the real field or a p-adic field. Allow
repetitions, with individual torus Haar measures, pinning scales \(t_i\) and
additive parameters. Fix group Haar measure \(\mu\), a group test \(f_0\), and a
complex number \(\epsilon\) with \(\epsilon^2=1\). The theorems
`exists_realComparisonFamily_iff_stableSign` and
`exists_padicComparisonFamily_iff_stableSign` ask for a single group test \(f\)
with \(f(-x)=\epsilon f(x)\), the same regular stable integrals as \(f_0\),
and `AllComparisonTransfers` at each index. Such a test exists exactly when
both conditions below hold.

1. `HasStableSign μ ε f₀` holds. Each [regular stable functional](StableFunctionals.md)
   on \(f_0(-\cdot)\) gives \(\epsilon\) times its value on \(f_0\).
2. There is a unique family \(g_i\) of ordinary torus tests satisfying
   [the regular comparison equations](RegularComparisonData.md) and
   `CentralTraceCompatible`. Thus \(g_i(-z)=\kappa_i(-1)\epsilon g_i(z)\), and
   \(\operatorname{vol}(T_i)g_i(z)/(\kappa_i(t_i)L_i)\) agrees at equal regular
   traces, where \(L_i\) is the real or p-adic lambda factor.

The ordinary torus tests are in `RealSheets.torusTests` over the real field
and Schwartz–Bruhat over a p-adic field. No continuity assumption is imposed
on the prescribed functions. Uniqueness concerns the torus tests. It makes
no assertion about uniqueness of the group test.

## Derivation

In the quadratic example of Kaletha's *Lectures on the Stable Trace Formula
with Emphasis on SL₂*, Example 3.37, pp. 74–75, the two transfer formulas
are related by the character comparison of *Covers of reductive groups and
functoriality*, Proposition 4.5.1 and Remark 4.5.2. The family criterion is a
derived application of [the ordinary image theorem](StableSign.md).
`allComparisonTransfers_real_iff` and `allComparisonTransfers_padic_iff` reduce
all the orbital equations to regular agreement with the actual ordinary
transfer. They use `realChi` and `exists_continuousChi_of_totallyDisconnected`
respectively. A solution gives the family of its ordinary transfers, and
`RegularComparisonData.unique` recovers uniqueness from continuity. Conversely
the ordinary image theorem realizes the specified tests at the required stable
integrals, and regular agreement recovers both orbital equations.
