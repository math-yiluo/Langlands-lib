# Simple strata on relative overorders

For a depth-zero simple stratum with parameter \(\beta\), the relative
period-one coarsening preserves the class of simple strata with that
parameter. The chain construction retains the zeroth lattice and gives
the base period and the two unit-group inclusions. Apply the
change-of-chain result for simple strata, derived from Bushnell–Kutzko
(1993), (1.4.13), with both depth parameters zero. This gives the
stratum on the coarser chain and relates the two levels through their
base periods. The resulting stratum is the one used for the relative
overorder of period one in (5.1.12).

## Statements

- `exists_simple_stratum_on_relative_period_one`. A depth-zero simple stratum `[𝔄, n, 0, β]` has
  a simple stratum `[𝔄', n', 0, β]` with the same parameter and
  `n' e(𝔄) = n e(𝔄')`. The chains have the same zeroth lattice, and the chain of `𝔄'` satisfies
  the following properties.
  - Its period is `e(F[β]|F)`.
  - The units satisfy `U(𝔄) ≤ U(𝔄')` and `U¹(𝔄') ≤ U¹(𝔄)`.
  - Its `𝔬_{F[β]}`-chain has period one.
- `LatticeChain.exists_subfieldPeriodOneCoarsening_refining`. A chain normalized by `E^×` for
  a subfield `E` acting on `V` has a coarsening, also normalized by `E^×`, of period `e(E|F)`
  (relative period one), all of whose lattices are lattices of the original chain. The
  construction is the one of `subfieldPeriodOneCoarsening`: keep every `d`-th lattice, where `d`
  is the shift of the chain under a uniformizer of `E`.
- `exists_simple_stratum_period_one_refining`. A depth-zero simple stratum `[𝔄, n, 0, β]` has a
  simple stratum `[𝔄_M, n_M, 0, β]` with the same parameter whose chain has period
  `elementRamificationIndex F β`, so that `𝔅_M` is maximal, and all of whose lattices are lattices
  of the chain of `𝔄`. This is the order `𝔄_M ⊇ 𝔄` of BK93 (5.1.12), printed p. 162, with `𝔅_M`
  maximal.
