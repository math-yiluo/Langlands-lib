# Tate-weighted transfer on the regular elliptic locus of SL₂

Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, pp. 58–59, Example 3.4, (3.5.1), Proposition 3.28 and Example 3.37, relates the difference of the two rational orbital integrals to the cohomological weight of the nonidentity dual element. Here the [explicit relative invariant](OrbitalInvariant.md) gives this comparison over any characteristic-zero nonarchimedean local field \(F\). We use \(E=F[\sqrt d]\) for a nonsquare \(d\).

`readsClassSign_iff_orbitalClass` is algebraic. For a matching pair \(z,\delta\), the class of every geometric transporter is the norm boundary of \(\delta_{01}/\operatorname{im}(z)\). The scheme-to-matrix comparison supplies a transporter for this class, and the transporter theorem identifies the class at every choice of transporter. Thus existence of a pairing value and its specified graph need only be checked on `orbitalClass`. Over \(F\), local torus duality gives existence and `orbitalClass_pairing` computes the graph with `quadraticKappa`, the fixed point \(-1\). This proves `readsClassSign_tate`.

`Geometric.tateIntegral` uses the actual `StableOrbit.kappaOrbitalIntegral`, the transported quotient measures and the [weight on the cohomology kernel](GeometricKappa.md). For a regular point \(z\) and a non-norm \(u\), `tateIntegral_eq` gives
\[
 O^\kappa_z(f)=O_{\mathrm{embed}(z)}(f)-O_{\mathrm{scaled}(z,u)}(f).
\]
It follows that the left side is independent of the choice of algebraically closed separable closure and of \(E\)'s embedding into it. Both sides use the same pair of orbital measures. The equality uses the integral convention of `orbitalDifference` for arbitrary functions and makes no convergence assertion.

For a family of regular quotient measures the [ordinary transfer equation](Transfer.md) becomes
\[
g(z)=\mathrm{normWeight}_d(t)\,\mathrm{baseFactor}(v,L,z)\,O^\kappa_z(f)
\]
at every regular \(z\). The same criterion applies to `genuineEquiv` of \(g\) if \(L^2=\mathrm{normWeight}_d(-1)\), and to its `auxiliaryComparison` for χ-data with the parameter cancellation identity. These last two equivalences use `transfersRoot_iff` and `transfersAuxiliary_iff`, in the conventions of Kaletha, *Covers of reductive groups and functoriality*, Proposition 4.5.1, Remark 4.5.2 and §4.7.
