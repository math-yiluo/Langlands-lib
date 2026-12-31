# Conjugation of regular weighted orbital integrals

`RegularConjugationStatement` gives the regular case of Waldspurger,
*Une formule des traces locale pour les algèbres de Lie p-adiques* (1995),
III.3(f), p. 50, in the convention \(x=g^{-1}\). Thus the conjugated
test satisfies \(f'(\operatorname{Ad}(g)Y)=f(Y)\). The empty set of
positive roots represents the full group. `ProperFace R a` ranges over
the remaining faces of the root arrangement.

Work over a nonarchimedean local field of characteristic zero, with
Arthur heights for \(M\) in \(G\). For each proper face \(Q\), fix
parabolic coordinates \(i_Q,L_Q,U_Q,K_Q\) and heights for \(M\) in
\(L_Q\) satisfying `RefinesFace`. There is a family of linear maps on
Schwartz–Bruhat tests
\[
 (T_{Q,g} f)(Y)=\int_{K_Q\times\mathfrak u_Q}
 f\big(\operatorname{Ad}(k^{-1})(i_{Q,*}Y+N)\big)
 v'_Q(kg^{-1})\,dk\,dN .
\]
Here `facePrime` computes the prime weight from the chamber heights and
`LieParabolic.Matches` fixes the additive measure relative to the
unipotent group measure. `IsFaceTransform` includes absolute convergence,
`IsParabolicTransform` and a common open group of periods on the target
for any given open group of input periods, uniformly in \(g\).

Let \(X\) be regular in \(G\), with full rational stabilizer contained
in the image of \(M\). For each \(Q\) choose \(z_Q\) regular in \(L_Q\).
`CompatibleFaceOrbit` requires \(i_{Q,*}z_Q=X\), the Iwasawa measure
identity, and a topological isomorphism of the stabilizers induced by
\(i_Q\) preserving their Haar measures. With the associated quotient
measures the conclusion is
\[
 J_M^G(X,f')=J_M^G(X,f)+
   \sum_{Q\ \mathrm{proper}} J_M^{L_Q}(z_Q,T_{Q,g}f).
\]
Each descended orbital integrand is absolutely integrable.

This formulation combines `OrbitalFacesStatement` with the factorization
in `FaceCoordinatesStatement`, the representative formula from
`WeightedOrbitalStatement` and the change of variables in
`ParabolicDescentStatement` with its displacement and test hypotheses.
The parabolic charts, their compatibility and the orbit measures are
inputs. The singular limits of III.2 are outside this regular formula.
