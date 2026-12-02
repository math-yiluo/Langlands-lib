# Derived residue reduction at a separably closed point

Let \(E/\mathbb Q_\ell\) be a finite intermediate extension in
\(\overline{\mathbb Q}_\ell\), with integers \(\mathcal O_E\) and residue field
\(\kappa_E\). Let \(s=\operatorname{Spec} k\) for a separably closed field
\(k\). The homomorphism `integralPointResidueHom` is the residue map in the
coefficient universes of the integral point sections and the finite
coefficient equivalence. The functor `pointResidueCohomology` takes an
integral pro-étale complex on \(s\) to the derived pro-étale sections of its
derived residue reduction.

`IntegralPointResidueTriangleStatement` asserts that for any such complex
\(K\) and any \(\pi\) generating the maximal ideal of \(\mathcal O_E\), there
is a distinguished triangle
\[
  M \xrightarrow{\pi} M \longrightarrow
  \operatorname{Res}_{\mathcal O_E}^{\kappa_E}
    \mathrm{R}\Gamma(s_{\mathrm{pro\acute et}}, K\otimes^{\mathrm L}\kappa_E)
  \longrightarrow M[1].
\]
Here \(M\) is the value of the derived integral point sections on \(K\).
The scalar restriction puts the triangle in the derived category of
\(\mathcal O_E\)-modules.

The proof `exists_distinguished_pointResidueCohomology` applies the exact
integral point sections functor to the uniformizer triangle for derived
extension of scalars. At the abelian level, the equivalence from regular
module maps to sections at the terminal pro-étale object sends scalar
multiplication on the restricted module to multiplication by its residue.
The finite coefficient equivalence then supplies the linear sections
comparison. This comparison passes to derived categories because the
sections functors in it are exact at \(s\). The same regular module
calculation identifies the first arrow after applying integral sections as
the derived central action of \(\pi\).

This is the point-sections construction of the pinned weil-conjectures
module `WeilConjectures.TraceFormula.PointFiberReduction` applied to the
residue-field sequence from
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedComplete.Uniformizer`.
The latter gives the short exact sequence on coefficient ring objects and
the resulting distinguished triangle on integral complexes. The
identification of the residue sheaf uses
`residueFieldModuleSheafIsoOfSection` and `residueFieldSectionFac`.
