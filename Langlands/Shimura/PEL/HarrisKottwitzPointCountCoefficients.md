# Torsion coefficients of the integral Harris Hecke correspondence

`PointCountLevelCoefficients` gives the coefficient diagram at a
represented tame level \(U\) of the integral Harris moduli functor at the
fixed hyperspecial level. Let \(\ell\ne p\) be the coefficient prime and
\(\lambda\) a place of the coefficient field above \(\ell\). Evaluation
of tame frame translations at \(\ell\), followed by extension to
\(K_\lambda\), is `tameLambdaAction`. The \(\ell\)-component of the
prime-to-\(p\) Tate frame is the frame of the \(\ell\)-power torsion of
the abelian scheme in the moduli problem.

Choose a \(U\)-stable full \(\mathcal O_\lambda\)-lattice \(\Lambda\) in
the representation at \(\lambda\). At stage \(r\ge 0\) the module is
\(\Lambda/\mathfrak m_\lambda^{r+1}\Lambda\), where
\(\mathfrak m_\lambda\) is the maximal ideal of \(\mathcal O_\lambda\).
The structure requires the normal tame refinement given by the kernel
of the action on that reduction and an integral representative at this
level. Its trait model supplies the finite geometric torsor with
quotient action. The structure identifies the torsor projections, deck
transformations and transitions with the corresponding level maps via
the representing isomorphisms. The action on the coefficient module is
the lattice reduction action. This describes the integral tame covers
used for the smooth coefficient sheaf in Kottwitz, *Points on some
Shimura varieties over finite fields*, J. Amer. Math. Soc. 5 (1992),
§§5–6, printed pp. 391–393.

`PointCountLevelCoefficients.coefficients` applies
`etaleAssociatedVaryingSystem` to those torsors and equivariant lattice
reductions, including the transition maps from `successorReductionSystem`.
The `lisse` field requires the actual diagram on the closed fibre to
satisfy `IsLisseReductionSystem`. This expresses local freeness and
stalkwise reduction with the indexing of
`FrobeniusCorrespondenceLefschetzStatement` over the single complete DVR
\(\mathcal O_\lambda\).

For the Hecke intersection \(W_g\) the two étale legs use the identity
and the transporter \(\operatorname{op}(g^{-1})\) for the ordinary
representative \(g\). `PointCountHeckeCoefficients` gives a natural
transformation from the second pullback to the first. At each stage it
requires a represented common tame refinement of \(W_g\) with a finite
étale surjective level map to \(W_g\). The two lifts to the coefficient
cover are induced by actual level arrows carrying the respective
translating elements, with their triangles over the base model.
On each étale chart of this refinement, evaluation in the first
frame after the map equals evaluation in the second frame followed by
the reduction of \(\ell^{e_g}\xi(g_\ell)\) on the lattice. The equation
uses the inverse-image composition and restriction comparisons and the
restriction isomorphism for constant sheaves.

`transportScalar` is the nonzero factor \(\ell^{e_g}\) in \(K_\lambda\).
The fixed-point trace is divided by it to use the ordinary Hecke
weights. The scalar and the trace convention follow the integral
correspondence and its action on coefficient stalks in Kottwitz,
J. Amer. Math. Soc. 5 (1992), §16, printed pp. 429–434.
