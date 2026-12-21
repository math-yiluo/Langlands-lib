# Generation of the proper orbital sum

`OrbitalGenerationStatement` isolates the support induction implicit in
Arthur, *A stable trace formula I*, §7, pp. 93–94. It applies to a
solution of the simultaneous coefficient equations with a family of
proper Levis at each setting.

For an auxiliary extension, `imageVector` first discards the indices
outside the stable basis. A remaining index contributes its transfer
image if the image exists and belongs to the chosen target part, and
zero otherwise. `project` extends this operation linearly on one source
part. There is no endoscopic weight in this map.

The external compatibility `InductionTransfer` is the form of local
transfer needed on stable induced elliptic classes, with the projection
to semisimple parts explicit. It asks for zero or induction from an
elliptic image on an ambient Levi. `EllipticImage` allows the stable
identity term of a quasi-split Levi and images of its proper elliptic
pairs. This formulation uses the compatibility of induction with
transfer in §5, pp. 76, 78, and the distinction between irrelevant
terms and images of elliptic pairs as on p. 140. It is an input about
individual induced distributions, independent of their orbital
coefficients. The statement does not establish that compatibility for
particular endoscopic data.

In addition to this input, the statement requires the adjoint restriction
laws of §5 and generation of the invariant blocks by the ordinary
elliptic classes as in (2.8). Its conclusions are generation of the
proper sum, generation of the residual and the support bounds for the
orbital expansions at all settings. This uses the lower coefficient
equations without imposing Global Theorem 1 or 1′ on the smaller groups.
