# Descent of the exterior pairing to relative cohomology

The internal structure `ExteriorPairing` records a conjugate-linear bracket map preserving the relative subalgebra, a sesquilinear coefficient pairing satisfying the corresponding skew identity, and a list of arguments satisfying `CochainFamily.IsBracketList`. With these inputs `ExteriorPairing.pairing` pairs two relative cohomology classes in arbitrary degrees. No nondegeneracy assertion is included.

The map `CochainFamily.homogeneous` regards an alternating cochain as a family supported in its own degree. The family differential agrees with the Chevalley–Eilenberg differential, parity acts by the degree sign, and insertion from the relative subalgebra vanishes on relative cochains. In particular a cocycle gives a closed family. In positive degree a coboundary gives the differential of a horizontal family, and in degree zero it is zero.

The relative Stokes identity of `ZuckermanPairingStokes` now shows that the exterior pairing vanishes on a coboundary against a cocycle in either order. The parity scalar in the second calculation is nonzero. Taking the quotient first in the conjugate-linear variable and then in the linear variable gives the pairing. `pairing_mkQ` computes it on representatives.
