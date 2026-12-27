# Detecting global norm-zero classes by localization

This is a criterion for the global cocharacter group used in the exact
row of Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.8, Theorem 3.8.1. It applies to any
coefficient pair with a finite splitting level.

`placeAction` restricts the coefficient action along the decomposition
homomorphism. `EventuallyLocalNormZero` asks for a local open normal
subgroup such that at each global level whose induced local subgroup
is contained in it, the local norm kills every representative of the
given local class.

For an admissible tower, `mem_globalNorm_iff` says that a class of the
absolute degree-zero quotient belongs to `globalNorm` exactly when its
localization satisfies this condition at every place.

* A finite representative of norm zero gives local representatives of
  norm zero by `globalNorm_local_representatives`. At a local splitting
  level the norm is invariant under the decomposition group and thus
  kills all local augmentation differences. Its vanishing persists on
  refinement by the relative index formula in `PairingKernelProof`.
* Conversely descend the absolute class to a splitting stage of the
  admissible tower. `refine_at_places` shrinks the global open normal
  subgroup to meet the finitely many local thresholds, retaining the
  same set of places. It uses closedness of the decomposition embeddings
  and induction on this set. The direct image at this finer level still
  represents the original class. The local tests imply that its norm
  vanishes at the chosen lift of every place in the set, by the
  transported sum formula. The norm is invariant under simultaneous
  translation of positions and coefficients. Transitivity on each orbit
  therefore forces it to vanish everywhere.
