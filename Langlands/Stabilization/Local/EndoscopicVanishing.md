# The endoscopic chamber sum

`EndoscopicSpectrum.EndoscopicVanishingStatement` is the spectral argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.3.7, p. 968. Fix the test function and the elliptic character of the
proper Levi. In a common affine chart let $R$ index the roots of the ordinary
group. For a rational function $F$ write `Vanishes` if some list of poles on
these rays both clears $F$ and gives

$$
\sum_{P\in\mathcal P(R)}\omega_P(x)\,\mathrm{shifted}(σ,ν_P,F,x)=0
$$

for every lattice height $x$ and every system of contours deep for that list.
`IsDeep` includes a choice of chamber direction. One list works for all $x$.
The function $F$ represents the spectrum after removal of the affine
exponential at the origin. The shifted coefficient includes the inverse
exponential at $x$.

* `FirstVanishingStatement` treats (1) on p. 968. For each stable summand of
  VIII.3.1(1), assume vanishing with weights restricted to its symmetric set
  of roots as in VIII.2.4. The chamber restriction formula of VIII.1.8
  converts it to vanishing for $R$. The conclusion applies to any finite
  linear combination, hence to the coefficients of `EndoscopicFamily.theta`.
* `AssemblyVanishingStatement` treats the sum over elliptic data. Write $T$
  for the ordinary height sequence and $c_i$ for the stable sequences already
  evaluated at the stable characters. The slice identity $T(x)=\sum_i c_i(x)$
  and support in $Λ∩Γ_i$ are the inputs from transfer in VIII.3.6, where $Λ$
  is the ordinary lattice and $Γ_i$ the stable one. These hypotheses apply
  after forming each first map. The lattices are full and every vector of
  $Γ_i$ has a positive multiple in $Λ$. Assume rapid decay on $Γ_i$ and that
  the Fourier series there is the imaginary restriction of a function with
  the first vanishing property. Then the series on $Λ$ for $T$ has a rational
  continuation satisfying the same vanishing property for the ordinary Haar
  probability.

The two implications take `Schwartz.ChamberRestrictionStatement` and
`Schwartz.FourierSeriesStatement`, respectively, as analytic inputs. They
operate on spectral data. The stable vanishing theorem, character
decomposition and geometric transfer identities enter through the stated
hypotheses. No equality between the ordinary and endoscopic maps is needed.
