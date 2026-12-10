# The operator induced by a twist on relative cohomology

In the notation of `HarishChandraPair`, let \(D\) be a complex Lie algebra
endomorphism preserving \(\mathfrak k\). Assume it carries the adjoint action of
\(k\) to that of \(\theta_K(k)\), where \(\theta_K\) is a group endomorphism of
\(K\). The coefficient map \(A\) intertwines the action of \(\theta_K(k)\) with
that of \(k\) and the action of \(DX\) with that of \(X\).

`EquivariantTwistedCohomologyOperatorStatement` asserts existence and uniqueness
of a linear operator on relative \((\mathfrak g,K)\) cohomology taking \([c]\) to
\([c']\) whenever the two cocycles satisfy
\[
c'(X_1,\ldots,X_q)=A\bigl(c(DX_1,\ldots,DX_q)\bigr).
\]

Clozel uses the induced action of an involution on relative cohomology in
§3.2, p. 110. For an involution the inverse maps on the arguments equal the
forward maps. The general construction composes pullback on cohomology with
the coefficient map. The composition sends each cocycle to a cocycle with
the displayed formula. Since cocycles represent all cohomology classes,
this formula determines the operator. [Clozel 1991, §3.2](https://www.numdam.org/articles/10.1007/BF02699257/)
