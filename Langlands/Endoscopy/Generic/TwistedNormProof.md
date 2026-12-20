# Proof of the regular limit and norm for a twisted trace

`Langlands.Endoscopy.Generic.twistedNorm` proves `TwistedNormStatement` at
its full universe generality. Write $D$ for the twisted distribution of the
twisted extension $W$, $T$ for the Fourier transform `pairingFourierSB`,
$c_r$ and $b_j$ for the regular and lower germ coefficients, $μ_r$ and
$λ_j$ for the regular and lower orbital distributions, of degrees $m$ and
$m_j<m$, and $f_i$ for the test of the $i$-th compact type. The hypothesis
`TwistedGerm` supplies one neighborhood $U$ of zero on which the expansion
$D(Sφ)=\sum_r c_rμ_r(Tφ)+\sum_j b_jλ_j(Tφ)$ holds. The proof uses this
expansion twice, with two different choices of test, and the module also
proves the general fact `twistedDifferences_le_ker` used in the second.

## A fixed test under contraction

The private lemma `twistedLimit` proves the first conclusion
`RegularChart.HasLimit`. Fix a test $φ$ on $X$ and write
$φ_i=\mathrm{regularDilation}(m,t_i,φ)$. Since $t_i→0$, the supports of
the $φ_i$ eventually lie in $U$ (`GermDilation.small`), so eventually
$D(Sφ_i)$ is given by the expansion at $φ_i$. By square homogeneity,
`GermDilation.scaled` computes each orbital value after Fourier
transformation: $μ_r(Tφ_i)=μ_r(Tφ)$, because the regular degree equals the
normalizing degree $m$, and $λ_j(Tφ_i)=δ(t_i)^{m-m_j}λ_j(Tφ)$, where
$δ$ is `dilationRadius`, the Haar modulus of multiplication on the base
field. Since $δ(t_i)→0$ (`GermDilation.tendsToZero`) and $m-m_j>0$,
every lower term tends to zero, and the finite sum of the lower terms does
too. Hence $D(Sφ_i)$ tends to $\sum_r c_r μ_r(Tφ)$, which is the limit
required by `HasLimit` for the distributions $μ_r∘T$.

## Twisted conjugation differences

Let $e(g)=aga'^{-1}$ with $a'=θ(a)$ preserve the Haar measure $ν$. The
private lemma `pullbackAction` shows
$$
  ρ(f∘e)\,W=ρ(a)^{-1}\,ρ(f)\,W\,ρ(a)
$$
for every test $f$: change variables by $e$ in the algebraic integral
(`AlgebraicIntegral.integral_comp_measurePreserving`), move the linear map
$ρ(a)$ through it (`AlgebraicIntegral.integral_linearMap`), and use the
intertwining relation $Wρ(g)=ρ(θ(g))W$. The finite-rank trace is
invariant under conjugation by the invertible operator $ρ(a)$
(`FiniteRankEnd.trace_conjugate`), so $D(f∘e)=D(f)$. Therefore the public
theorem `twistedDifferences_le_ker` places the whole span
`twistedDifferences` in the kernel of the twisted distribution. It is
stated for an arbitrary Hausdorff, locally compact, totally disconnected
group with a Haar measure, an admissible representation and a twisted
extension for an arbitrary automorphism $θ$.

## A varying test isolating the orbit

The private lemma `isolatedValue` shows that eventually
$c_{r_0}=d\,D(f_i)$. Apply `IsolatesCompact` to the neighborhood $U$. At
all sufficiently high levels it gives a test $φ$ supported in $U$ with
$Sφ-d f_i$ in `twistedDifferences`, hence $D(Sφ)=dD(f_i)$. The orbital
values of $Tφ$ are $1$ at $r_0$ and zero at every other regular orbit and
every lower term, so the expansion gives $D(Sφ)=c_{r_0}$.

## The trace on the compact types

Assume `UnitWhittakerAction`: a nonzero Whittaker functional $Ω$ exists,
and a scalar $s$ with $|s|=1$ satisfies $ℓ∘W=sℓ$ for every Whittaker
functional $ℓ$. In particular the space of Whittaker functionals is
nontrivial. The private lemma `invariant_space` shows that $W$ preserves
the isotypic space of every compact type invariant under $θ$: if $k=θ(h)$
with $η(h)=η(k)$ and $v$ is isotypic, then
$ρ(k)Wv=Wρ(h)v=η(k)Wv$. Since the compact types are eventually
invariant, `compactTrace` applies with $A=W$, using
`Whittaker.multiplicityOne` for the irreducible admissible representation
of the general linear group as the multiplicity hypothesis. It gives
$D(f_i)=s$ at all sufficiently high levels.

Choosing a level at which both eventual equalities hold gives
$c_{r_0}=ds$, so $\|c_{r_0}\|=d\,|s|=d$ because $d>0$.
