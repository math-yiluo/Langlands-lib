# Uniform compact types for real endoscopic theta

`RealEndoscopicTypesStatement` gives a representative form of the finite
compact type assertion in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, IX.6.6, p. 1095. It applies to any of the three
rows there. Endoscopic factors and transfer of the ambient input are those
of `RealFirst`. The output is a family of almost compact classes in the
finite height quotients of `RealAssembly`. `localizeComponents` evaluates
the cutoff maps on each component using the same compactly supported smooth
function $b$ on the common height space.

Fix a finite set $\Omega$ of input types. There is a finite set $\Omega_M$
in the disjoint union of the compact duals of the Levi components such that,
for every $f$ of types in $\Omega$ and every $b$, the localization of
$\Theta f$ has a representative with left and right types in $\Omega_M$.
Here `CompactTransfer.HasTypes` uses inverse left translation and direct
right translation on each twisted point space. The set $\Omega_M$ is chosen
before either $f$ or $b$.

The statement uses the stable bounds and bounded transfer on input types
of `RealEndoscopicBoundsStatement`. For each endoscopic datum, the levels
`L` are increasing subspaces whose localizations have stable representatives
of the specified types. The row bounds there are hypotheses. Agreement with
the first maps after transfer is required on the almost compact classes.
On compact representatives the simultaneous transfer `T` has the control of
IV.3.4–5 as expressed by `CompactTransfer.Control`. Assume that the transfers
determine the quotient `q` and that a representative of each localization
has transfers obtained by the corresponding stable cutoffs. These conditions
identify the compact and almost compact coordinates. The conclusion concerns
representatives modulo `q`, with one family of types for all cutoffs.
