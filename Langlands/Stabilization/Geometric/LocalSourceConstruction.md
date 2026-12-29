# Source maps from compact modifications

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 27–39, constructs the local maps of (3.1) and the principal case of
(3.2) by comparing the original weighted integrals with compact
modifications. Here the compact rows supply both the support bound and the
character law needed by the interpolation argument.

For a central inclusion `e`, `Inclusion.CompactRow.sub` forms the difference
of two rows on compact tests. The union of their two compact bounds works
for each fixed input. Linearity of subtraction preserves the translation
and evaluation formulas. In `law`, shifting the argument translates the
input slice and multiplies its value by the inverse central character. If
the modified value is
\[
 c(f,p)=I(E_p)(f_{H_G(p)})+E_p(\theta f),
\]
the second summand transforms by the same character because it is an
orbital evaluation of a Levi test. Subtracting gives `uncorrected`, the
character law for the first summand on the common regular domain.

`existsUnique_projected` uses surjectivity of the lift of central elements
to apply `CompactRow.bounded` to the varying slices. A height section
then gives the required section bound. With the assumed germs, separation,
compatibility and vanishing on induced rows, `exists_cuspidal` produces
the map into the cuspidal subspace for the specified family of Levis.
The regular characterization gives equality pointwise for any two such
maps. The compact representative after correction need not be unique.
`Realizes` also gives the geometric pairing with finite height support.

`ordinary_construction` applies this argument to the modified endoscopic
row minus the modified invariant row on the parabolic null space.
`principal_construction` applies it to the modified stable row on the
unstable part of that space. The principal correction formula uses the
vanishing of the stabilization term on inputs with unstable slices.
In both proofs the germ expansion at each centre uses the specified
descent or central alternative. At a central point the translated
parabolic conditions hold on the selected height slice. Descent on induced
rows supplies the vanishing, using instability of the slice in the
principal case. The expansion, comparison and descent inputs, the
identification of modified rows with compact-input families and the
central inclusion with surjective lift are hypotheses of these results.
