# Localizing a supplementary expansion on a Hecke system

`HeckeSupplementaryStatement` is a derived step in the product argument
of Arthur, *The Endoscopic Classification of Representations*, §3.5,
pp. 161–164, from the finite sets used for (3.5.9) to the supplementary
terms in (3.5.12). It specifies sufficient conditions for covering the
spectral indices and for realizing the local characters on ordinary tests.

Fix an admissible Hecke system, elliptic labels and local symmetries,
a spectral expansion on its family, and the distinguished member and
place of a place expansion. The two data hypotheses are as follows.

* `CofinalRows` allows any one datum and any initial finite set of places
  to be included in a localization. The chosen datum's outside units
  lie in its prescribed levels. `RowsAt` requires the source levels, the
  initial bad places, inclusion of the active data and a `RowModels`
  realization. The distinguished place belongs to the set. If the
  distinguished datum is selected, each nontrivial supplementary label
  has a `Placed` realization there, with the same marking of the rows
  as in `RowModels`. This includes transport on the ambient induced
  block and conjugacy on the descended constant terms.
* `AtPlace.Inducing` supplies ordinary standard traces and inducing
  blocks for every finite list of basis labels, with transports of the
  lifted actions along outer automorphisms.

Assume the results collected in `HeckeSupplementaryLemmas`, including
compact averaging, comparison and regularity of the products, descent
of lifted traces and the ordinary averaging identity. Then each spectral
index is active in some `AtLocalization` containing any prescribed finite
set of places. In particular its distinguished factor, when the member
is selected, expresses each nontrivial supplementary trace as a scalar
multiple of a nontrivial local occurrence. Also `AtPlace.StandardModels`
holds, giving standard character realizations for all finite selections.
The localization can vary with the index and the prescribed set.
