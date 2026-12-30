# Detecting tests and ordinary density at a mixed level

This combines the two kinds of local test functions in the ordinary level
character calculation for Arthur, *A stable trace formula I*, §3,
pp. 38–39 and §6, pp. 88–89.

`SchwartzIndex` records finite left compact type for a Schwartz–Bruhat
function. All such functions have this property for a given compact
subgroup by `schwartz_finite`. `schwartz_outer` uses a compact clopen
neighborhood of the first point avoiding the second when the points
differ. Its indicator isolates the first point. Products and conjugates
retain local constancy and compact support. `mixed_outer` combines this
criterion at the totally disconnected places with `arch_outer` at the
infinite places.

For a smooth connected reductive group with the given `LevelModel` and
level measures, `LevelModel.detecting_expansion` takes a unitary class
\(\pi\) and a family of representatives. It finds a two-sided compact-finite
outer index whose integrated action on \(\pi\) is nonzero. For that same
index the ordinary density of **each** unitary class \(\sigma\) admits a
pointwise finite sum of products of continuous functions on the individual
height kernels. The length can depend on \(\sigma\) and is uniform in the
representatives within the family. The proof uses the level realization,
`Realization.detects` and `Realization.density_expansion`. Admissibility
and the local realizations are part of the level model. Matching with
endoscopic terms is a separate issue.
