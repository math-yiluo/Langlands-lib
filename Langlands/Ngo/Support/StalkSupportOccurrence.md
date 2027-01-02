# Detecting support occurrences by a single stalk degree

The occurrence set of a support in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.3 (pp. 115–116), records the perverse degrees containing a simple factor of that exact support. `StalkSupportOccurrenceStatement` gives a local criterion for this set, derived from the generic form of simple perverse sheaves and the absence of quotients on the boundary.

Let \(X\) be Noetherian of finite type over a finite or geometric field of characteristic different from \(\ell\). Write \(Z=\overline{\{x\}}\) and \(z=\dim Z\). A simple perverse sheaf \(T\) has closed support \(Z\) exactly when its ordinary stalk in degree \(-z\) at \(x\) is nonzero. The degree matters because a sheaf supported on a larger set can have nonzero stalks at \(x\) in lower degrees.

Let \(C\) be a retract of a complex \(A\) satisfying `SplitPerverseDegrees`. For each integer \(n\), the criterion is
\[
 n\in \operatorname{occ}_C(Z)\quad\Longleftrightarrow\quad
 H^{-z}\bigl(({}^p H^n C)_x\bigr)\ne 0.
\]
The splitting hypothesis concerns simple subquotients within each perverse degree of \(A\). No splitting of the perverse filtration of the complex is required.
