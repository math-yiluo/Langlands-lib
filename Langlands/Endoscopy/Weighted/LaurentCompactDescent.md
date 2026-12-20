# Laurent series transfer in compact twisted descent

`LaurentCompactDescentStatement` applies the nonstandard comparison at the
common elliptic indices of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §6.3, pp. 171–173. For (21) use the correction in the
errata of 3 November 2009, §1, p. 1. The first family gives the epsilon
term and the second gives the barred term. The coefficient multiplying
the barred stable value is the inverse relative index.

Take `CompactLieData` over a characteristic zero model field. Write $p$
for the residue characteristic of its local field and require the same
residue characteristic for the valued overfield. For the given finite
family assume

$$ p > \max\left( |\Gamma|,\ \sup_x \mathrm{pairedPrimeBound}(\psi_x)\right). $$

The bound applies to this family and quotient. No bound for the range of
possible descent data is asserted.

`LieEvaluation.PresentsLocal` compares a covered Lie evaluation with a
stable local family at a given parameter. It asks for a matching of the
towers carrying the distinguished node to the full node and equality of
the ordinary sums at related nodes. `CompactLieData.LaurentAt` asks for such
presentations at all regular parameters for both covers at one common
index. It uses unramified families in corresponding frames, an invariant
first frame, invariant Levi directions on the first side, and paired
centralizer measures at integral regular parameters along the prescribed
correspondence. Over Laurent series over the residue field it requires
the geometric model inputs on both diagrams and `PairedLocalIdentity`
for families on those diagrams.

Assuming these data at each index and the individual comparison results,
the conclusion gives the full regular identity `P.nonstandard` on the
covered evaluations, correspondence of the projected parameters, and a
realizing fixed center diagram at each common index with

$$ c_I/c_J=[S_1:S_2]^{-1}=\rho.\mathrm{coefficient}(M),
   \qquad c_I s_I = c_J s_J. $$

The barred and epsilon descent sums are equal. With the separate standard
identity `P.standard` the ordinary expression equals the endoscopic regular
sum. This specializes the Laurent series comparison using the support
property of the local families and the central projections and reindexing
in `CompactLieDescent` and `InducedPairs`. It does not construct the
compact descent geometry or prove the integral identity in positive
characteristic.
