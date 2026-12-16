# Centralizers of commuting semisimple and nilpotent summands

`Langlands.GroupScheme.Lie.JordanCentralizerStatement` concerns an
affine group scheme \(G\) locally of finite type over an algebraically
closed field \(k\). Let \(S,N\in\operatorname{Lie}(G)\) satisfy
\([S,N]=0\). Assume that in every finite-dimensional matrix
representation the differential sends \(S\) to a geometrically
semisimple matrix and \(N\) to a nilpotent matrix. Then
\[
 I_{S+N}=I_S\cap I_N.
\]
The equality is an equality of subgroup functors and thus holds on
arbitrary test schemes. Each centralizer is `Lie.elementCentralizer`,
defined using the corresponding dual-number point.

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.3, p. 32,
reduces the centralizer of a regular Lie element to the centralizer of
its nilpotent part inside the centralizer of its semisimple part. This
lemma isolates that reduction for a given decomposition. It requires
neither regularity nor a construction of the two summands.
