# Strict dominance of the shifted highest weight

`StrictlyDominant Y f` means that the real part of $f$ is strictly
positive on the normalized coroot of every root positive at $Y$ (using
the real part of its value there). For a split Cartan in a finite
dimensional complex Lie algebra, `IsHighest.shift_dominant` proves this
condition for $\mu+\rho_Y$ given a highest vector of weight $\mu$ in a
locally finite representation. The half sum uses a `WeightBasis` of the
algebra.

The proof combines the following consequences of the rank one theory and
weight multiplicity invariance.

* For a positive root the raising element kills the vector. Restrict the
  action to a finite dimensional invariant subspace containing the
  vector and apply `IsSl2Triple.HasPrimitiveVectorWith.exists_nat`. This
  shows that $\mu$ takes a nonnegative integral value on the coroot.
* The coroot evaluation of $\rho_Y$ is real by the Cartan integers in
  `ReflectionRoot.exists_int`. By `exists_perm_weightBasis` applied to
  the adjoint representation, the reflection permutes the weights with
  multiplicities. Its image of the sum of positive roots has strictly
  smaller real value at $Y$ than the original sum. Indeed each selected
  summand contributes at most its image's positive part there, and the
  chosen positive root goes to its negative. By the reflection formula,
  this gives strict positivity of $\rho_Y$ on the coroot.
