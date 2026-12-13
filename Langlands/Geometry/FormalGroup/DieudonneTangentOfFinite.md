# Dieudonné theory of towers from finite groups

`pDivisibleDieudonneTangentOfFinite` proves `PDivisibleDieudonneTangentOfFiniteStatement`. Fix the family furnished by `FiniteDieudonneStatement` for a given prime. Its integral realization on every tower is the module of compatible sequences under pullback along inclusions. This is the passage to the limit of Demazure, *Lectures on p-divisible groups*, III §8, printed pp. 70–72, and Fontaine, *Groupes p-divisibles sur les corps locaux*, III §6, pp. 161–162.

* `DieudonneInverseLimit` identifies the level quotients and proves finite freeness. `DieudonneTowerHom` computes height, detects étaleness and constructs the contravariant $\mathbf Z_p$-linear equivalences on morphisms. `DieudonneReconstruct` uses finite models of the successive reductions to realize any finite free Dieudonné module by a tower.
* `DieudonneResidues` and `DieudonneTowerDual` identify the limit on the Cartier dual tower with the linear dual. They recover the finite pairings by division by $p^n$ modulo the Witt ring, which detects both adjoint identities and naturality.
* `DieudonneTowerBaseChange` extends the projections and applies tensor right exactness at level one to prove that the comparison is invertible.
* `DieudonneTowerCotangent` uses $pM\subset FM$ to compute the quotient by Frobenius at level one and then applies both finite cotangent comparisons.

All three conclusions concern that single integral realization. The separate finite interpretation of relative Frobenius is unnecessary for this implication because the input already includes the operator identities and the finite étale criterion. The proof is conditional on the finite statement.
