# Meromorphic chamber vectors and the regular ray criterion

`MeromorphicChambersStatement` connects `WeakRayStatement` to the
`HasRayValues` hypothesis in `InducedWeightedTrace`. Its intended application
is to the chamber operators of Waldspurger, *La formule des traces locale
tordue*, §2.7. The analytic hypotheses follow the form of the continuation
in `ParabolicPair.IntertwiningMeromorphicContinuation`, which has a
smooth compact picture as target and affine root hyperplanes as exceptional
sets. The criterion leaves existence of that continuation and identification
of its compact types as separate issues.

Let \(R\) be a root set with Levi space \(a\), and let \(V\) be a complex
Banach space. Fix a vector \(x\) and continuous linear maps
\(\ell_i:V\to H_i\) to complex normed spaces. For each chamber \(S\) take
a weakly meromorphic function \(F_S\) on a complex normed parameter space
\(Z\) with values in a complex module \(Y_S\) with a topology. More precisely,
`IsMeromorphicOn` holds off the union of a locally finite set \(D_S\) of
zero loci of entire scalar functions (`LocallyFiniteDivisors`). Take a
continuous linear map \(L_S:Y_S\to V\) and a scalar factor \(p_S\) real
analytic at zero in \(a^*\). These allow, for instance, application of a
fixed inverse followed by inclusion into a Hilbert realization, and a
scalar normalization at a regular parameter.

Fix real and complex linear homeomorphisms \(e:a^*\to\mathbb R^n\)
and \(C:\mathbb C^n\to Z\), respectively. Set
\(\eta(\Lambda)=\nu+C(i e(\Lambda))\) for a base point \(\nu\in Z\).
Suppose the prescribed compact type operators \(B_{i,S}\) satisfy

\[
 \ell_i\big(p_S(\Lambda)L_S(F_S(\eta(\Lambda)))\big)
   =B_{i,S}(\Lambda)\ell_i(x)
\]

near zero whenever \(\eta(\Lambda)\) avoids \(D_S\). The neighborhood may
depend on \(i,S\). Then `HasRayValues` holds. There is a single direction
\(\xi\) at which all chamber denominators are nonzero and there are vectors
\(c_S(t)\) meromorphic in norm at real \(t=0\) for each chamber. For each
\(i\), on a punctured neighborhood of zero one has simultaneously for all
chambers \(\ell_i(c_S(t))=B_{i,S}(t\xi)\ell_i(x)\).
