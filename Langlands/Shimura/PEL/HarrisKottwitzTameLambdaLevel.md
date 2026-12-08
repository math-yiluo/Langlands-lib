# The single-place coefficient levels in the Harris tame tower

At a coefficient place \(\lambda\) away from \(p\), `cmHarrisTameLambdaLattice` is the Harris lattice at the full product level with fixed hyperspecial level at \(p\). The tame subgroup acts through insertion with identity at \(p\), followed by inverse-unop. `cmHarrisPlaceAction_awayHom` computes the action by evaluation of the tame component at the rational prime below \(\lambda\).

`cmHarrisTameLambdaLevel` is the exact kernel level for reduction of this action modulo a power of the maximal ideal at \(\lambda\). This kernel is open because it contains the open kernel for the same power of the rational coefficient prime. The kernel levels form an inverse tower with forgetting maps. `cmHarrisTameCoefficientLevel_le_lambda` tests membership of the full coefficient kernel at the chosen factor \(\lambda\) and uses the same ideal inclusion to make the all-place tame level refine the single-place level.
