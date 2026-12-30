# Embedding the ambient and descendant centres

Arthur, *A stable trace formula II. Global descent formulas*, §3, pp. 30–31 and 37–39, compares central elements of the two dual groups in common torus coordinates. This module constructs the maps used in this comparison for a rational section and its represented centralizer, with connected reductivity supplied for both groups. It also treats the ambient embedding for any `Choice` of maximal torus.

## Coordinates

For $T\subset G$, `centreInTorus` is precomposition with the equivariant map $X_*(T)\to\pi_1(G)$. Characters into $\mathbb C^\times$ are written additively. Surjectivity on cocharacters gives injectivity on characters. `centreInTorus_apply` uses `torusFundamental` to express this map as the quotient by the coroot image followed by comparison with the choice defining $\pi_1(G)$.

`centreInTorus_range` identifies the image with the kernel of restriction to the simply connected preimage torus. For the reverse inclusion, descend a character trivial on the coroot image through the quotient and compose with the inverse of the comparison isomorphism. These are assertions on all complex points.

## Matrices and the common torus

For a dual model, `centreMatrix` composes with its torus embedding. `dualModelCentre` and `GaloisTransfer.mem_center_iff` identify its image with the full matrix centre. `PairLift.conj_central` and equivariance give the action of any matrix lift on this centre.

For an `EllipticPresentation`, `descendantInTorus` uses the factorization $T\to I$ through the represented centralizer. With separated ambient group, maximality there gives injectivity. `descendantInTorus_comp` is the compatibility with restriction along $I\to G$, obtained on characters by evaluating the identity `liftMap_comp` on each cocharacter.
