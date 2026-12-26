# Specialization from one entry

`Lift.EntryGerm` records the following single comparison on the punctured germ at zero.

This is a local form of the continuation argument for AGIKMS v3, Theorem 1.8.1 and §§2.1–2.3. Fix a complex line of inducing actions, a Weyl lift \(w\) represented in the compact subgroup, and a Jacquet line. Write \(J_z\) for the unnormalized map on the Weyl side and \(L_z\) for a same-Levi family. The only comparison required of \(L\) is
\[
 L_z(P,w^{-1}P'w)=T_w^{-1}J_z
\]
on a punctured neighborhood of zero, where \(T_w\) denotes left translation on the target. `Lift.entry_iff` proves the equivalent operator equality by cancellation of the translation.

`Lift.JacquetLine.whittaker_of_entry` assumes existence of an actual normalized value in the form `IsNormalizedValue`. On its dense open set the holomorphic representative has selected entry \(r_z^{-1}L_z(P,w^{-1}P'w)\). For analytic correction \(\kappa\) and \(a_z\kappa_z r_z^{-1}=1\) near zero off the center, the unnormalized map therefore agrees with \(a_z\) times the corrected operator at parameters accumulating at zero. The proof uses the finite flat expansions of the representative to evaluate this operator analytically. It continues the coefficient equation from an accumulating set in the connected Jacquet domain and takes the limit using \(c_z a_z\to1\), where \(c\) is the meromorphic coefficient. Meromorphy of the evaluated unnormalized Jacquet integral is a hypothesis. There is no separate meromorphy condition on all entries of \(L\).

`Conjugator.exceptional_of_entry` takes the coefficient equation on the residual action. It recovers compactness of the original representative by multiplication, translates both Jacquet continuations using the Iwasawa decomposition on the original source, and applies the preceding result with the translated unnormalized map. The selected entry and normalized value both belong to the original self-lift.
