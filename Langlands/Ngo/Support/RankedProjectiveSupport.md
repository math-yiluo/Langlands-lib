# Supports of summands of a projective direct image with polarized cap action

`RankedProjectiveSupportStatement` is a conditional geometric form of the argument for Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.2–7.3 (pp. 113–115), Proposition 7.4.10 (p. 121) and §§7.5–7.7 (pp. 122–131).

Let the base be an irreducible separated scheme of finite type of dimension \(s\) over an algebraic closure of a finite field of characteristic different from \(\ell\). Let \(Y\) be projective and surjective over the base with fibres pure of dimension \(d\). A smooth commutative group scheme \(P\) of relative dimension \(d\), quasi-compact and separated over the base, acts with affine stabilizers. Use a presentation of the fibre product by the two projections \(p,q\). Write \(A\) for the unshifted compact direct image of the unit on \(Y\).

There is a geometric action isomorphism on the pullback of \(A\) to \(P\), with the projection and action squares. Fix an alternating coefficient pairing on ordinary degree \(-1\) of relative homology. `HasRationalChevalleyModels` requires connected geometric fibres at the rational points, Chevalley quotient models with the specified radical comparison there, and nonvanishing of the top ample Chern powers with the indicated twists. Assume split perverse degrees and vanishing truncation steps for \(A\). On an open immersion \(j\), assume the shifted cap charts for \(A\) in degrees minus the dimensions of the point closures.

Take a retract \(C\) of \(A\) whose projector commutes after pullback with the chosen action isomorphism. Assume `HasSimpleColumnTests` for the integrated action, pairing, retract and open. For each simple perverse cohomology factor of \(C\) with support \(Z\) meeting that open, `SupportGeometryAtGeneric` gives the dimension formula, generic support form and free exterior action using the affine dimension at the generic point of \(Z\).

If the perverse cohomology of \(C\) has symmetry about \(s+d\), `SchemeSupportAt` gives a unique minimum affine dimension \(\delta_Z\) on \(Z\) and
\[
  \operatorname{codim}(Z)\leq \delta_Z .
\]
In case of equality, on some ambient open meeting \(Z\) the closed pushforward of a nonzero locally free sheaf on the support is a retract of ordinary degree \(2d\) of \(C\). Delta regularity implies this local direct factor assertion and implies full support when that ordinary sheaf is locally free. The pairing, tests, splitting, vanishing and symmetry remain hypotheses of the respective implications.
