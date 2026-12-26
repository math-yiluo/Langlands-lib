# Assembly of the Laurent realization by Ngô's local pairs (proof)

`Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures.laurentRealizationSteps` proves
`LaurentRealizationStepsStatement` of [NgoRealizationSteps](NgoRealizationSteps.md):
`LaurentHalfStatement`, `PairedFrameStatement`, `PairedDiscriminantStatement` and
`PairedHaarTransportStatement` imply `LaurentRealizationStatement` of
[NgoRealization](NgoRealization.md).

`laurentDisc k` is the $k$-algebra isomorphism $k[[t]] \cong \mathcal O$ onto the valuation ring of
$k((t))$, for the structure `laurentAlgebra k`: the ring isomorphism
`LocalField.Laurent.powerSeriesEquivValuedIntegers` followed by the equality of the two valuation
rings (`laurent_mem_integers`). Both send a constant $a$ to the constant power series $a$.

## Proof

Fix the data of `LaurentRealizationStatement`: an isogeny $\psi : A \to B$, a common action $\rho$
of $\Gamma$, the full Levi pair $M$, a finite field $k$ with `GoodResidueCharacteristic ψ k`, an
unramified quotient $\pi$, a frame $e$, induced diagrams $A_1, A_2$ and the characteristic $p$
with its conditions.

1. Common data. `LocalModel.exists_unramifiedTorsor` for the identity of $\Gamma$ gives an étale
   $\Gamma$-torsor $P$ over $k[[t]]$ and a frame $q$ over the geometric generic point on which
   Galois acts through $\pi$. `ToralTwist.exists_of_descent` (with `affineTwist` and `twistMap`)
   gives toral twists $M_A$, $M_B$ along $P$ for `ρ.first` and `ρ.second`, and `toralTwistWeyl`
   gives twisted Weyl schemes $W$, $V$. The lattice indices are units in $k$ (`pairedUnits`), so
   `toralDescent` gives isomorphisms $g, h$ with `IsPairedTwistIso ψ M_A M_B g h` and the square
   $\mathrm{cover}_B \circ g = h \circ \mathrm{cover}_A$.
2. Families. `LaurentHalfStatement` for $(A, \rho_1, A_1, e)$ and for
   $(B, \rho_2, A_2, (\mathrm{realPush}\,\psi) \circ e)$, both with $P$, $q$ and the twists above,
   gives the families $X$ and $Y$ with the prescribed diagrams. The hypotheses come from
   `GoodResidueCharacteristic ψ k` (good characteristic for both bases), `ρ.GoodAt p` (the group
   conditions) and `ρ.compat` (the actions preserve the simple roots).
3. Paired parameters. Let $mx$, $ny$ be measure systems and $b, c$ integral parameters with
   `PairedAt`. This gives toral points $X_p, Y_p$ with `PairedPoint ψ X_p Y_p`, charts $R, Q$ of the
   two families and Haar measures $dt, du$ used by them with `PairedHaar` in the chart
   coordinates. `LaurentHalfStatement` gives on each side the characteristic parameter, cameral
   torus, stable Lie orbit, pinned description, lattice chart, isomorphism from the chart torus
   and transported measure.
4. The second parameter. By `PairedFrameStatement` the lift of $X_p$ in the frame $q$ is carried
   by $g$ to the lift of $Y_p$. With the square of step 1, the parameter of $Y_p$ is $h \circ c$,
   where $c$ is the parameter of $X_p$. The two agree after the projection from the geometric
   generic point, which is an epimorphism (`FieldPoints.effectiveEpi_specMap`).
5. The local pair. The data above form a `LocalPair` over $k((t))$ with disc `laurentDisc k`,
   torsor $P$, actions `ρ.first`, `ρ.second`, twists $M_A, M_B$, Weyl schemes $W, V$, paired
   isomorphisms $g, h$, the integral point and parameter $c$ of $X_p$, the two cameral tori, stable
   Lie orbits and pinned descriptions. Its finite field is $k$ and its isogeny is $\psi$.
6. Measures. The pointing $(q, \text{lift of } X_p)$, its image under $g$ and the two lattice
   charts form `PairedCharts`. By `PairedHaarTransportStatement` applied to the two isomorphisms
   from the chart tori, the transported measures are paired in the lattice chart coordinates,
   which is `CameralHaar`.
7. Values. The stable values of the two families are the discriminant factors of $X_p$ and $Y_p$
   times the stable Lie integrals of the two orbits, and the factors are equal by
   `PairedDiscriminantStatement`, using that $X_p$ is regular (`toralRegular_of_toralOrbit`).
   The common factor is the discriminant factor of $X_p$.
