# Differentiation of continuous families on compact spaces

`differentiableOn_continuousFamily` upgrades pointwise complex differentiability
of a family parametrized by a compact space to complex differentiability in
the supremum norm. The pointwise derivatives must be jointly continuous in
the complex variable and the compact parameter.

At a fixed point, the continuous map of pointwise derivatives has bounded
operator norm. Evaluating these operators on a direction therefore defines a
bounded linear map into the space of continuous functions. The compactness
lemma `IsCompact.mem_uniformity_of_prod` controls the change of the derivatives
uniformly over the parameter space. The mean-value inequality on a ball gives
the same bound on each pointwise remainder relative to the increment. Taking
the supremum gives the Fréchet derivative criterion.
