# Regular condensed modules are acyclic for integral pushforward

`Langlands.ProEtale.CondensedRegularModuleIntegralPushforwardAcyclicStatement` asserts that for
a prime \(\ell\) and an integral morphism \(g \colon X \to Y\) of schemes, the regular module over
the pro-étale coefficient ring sheaf \(\Lambda_X\), with
\(\Lambda = \texttt{Profinite.padicAlgClRingObj}\ \ell\), is \(g_*\)-acyclic. The functor \(g_*\)
acts on module objects and acyclicity means the vanishing of every positive right derived
image. `condensedRegularModuleIntegralPushforwardAcyclic` proves the statement.

The proof first uses abelian sheaves. For a finite subextension \(E/\mathbf Q_\ell\) inside
\(\overline{\mathbf Q}_{\ell}\), the derived pro-étale direct image of the sheaf of continuous
functions to \(\mathcal O_E\) is the homotopy limit of a tower indexed by \(n\). The terms are
the pro-étale comparison pullbacks of the derived étale direct images of the constant sheaves
with values \(\mathcal O_E/\ell^n \mathcal O_E\). This is
`isHomotopyLimit_comparisonUpperStar_rightDerivedLowerStar_constantSheafTower`.

The étale direct image along \(g\) is exact. The proof transfers
`Etale.preservesFiniteColimits_lowerStar_of_isIntegralHom` from sheaves of
`ULift ℤ`-modules to abelian sheaves using the equivalence given by forgetting the module
structure. Thus the derived tower is isomorphic to a tower of degree-zero abelian sheaves
after taking étale direct image and then comparison pullback. The transitions come from the
surjective coefficient reductions and are epimorphisms, since the constant sheaf functor,
the étale direct image along \(g\), and the comparison pullback preserve epimorphisms.
Repleteness of the pro-étale site gives the degree-zero bound on the homotopy limit by
`DerivedCategory.isGE_and_isLE_of_isHomotopyLimit`.

Positive derived images of the continuous \(E\)-valued sheaf vanish by the colimit inverting
\(\ell\) on the integral sheaf. A second filtered colimit over the finite subextensions gives
vanishing for the underlying abelian sheaf of \(\Lambda_X\).
`rightAcyclic_lowerStar_of_rightAcyclic_forget` gives the module-object result, using flatness
of the condensed coefficient ring over the abelian sheaf tensor unit.

`rightAcyclic_geometricFiber_regular` applies the result to the geometric-fibre projection
\(p \colon \bar U \to U\) of a scheme over a field \(k\). The base-changed map
\(\operatorname{Spec}\bar k \to \operatorname{Spec}k\) is integral, and the geometric-fibre
pullback of the regular module is the regular module on \(\bar U\).

The proof uses the tower and coefficient colimit constructions in `weil-conjectures`
(`a25955cde4f85f67bef3149a6efc3efe20c22132`), in
`SixFunctors.ProEtale.Adic.IntegersSheafLowerStar` and `RightDerivedLowerStarColimit`.
It specializes the cohomological range argument in `LowerStarConstantBounded` to an integral
morphism, using exactness of étale direct image and the epimorphic transitions to obtain
vanishing in every positive degree.
