# Compact quotient test on level-fixed automorphic forms

`kottwitzAutomorphicLevelMap` sends level-fixed forms with the inverse
split central character to the level-fixed subspace of the compact
quotient Hilbert space.

On the image of this map, `quotientIntegratedAction_apply_automorphicLevel`
computes the compact test action for Kottwitz (1992), §4,
equation (4.1). First the finite Hecke element acts on the form,
using the chosen coefficient ring homomorphism to \(\mathbb C\).
The image of that form is then integrated against the real test
under right translation by the real norm-one group.

The measures are normalized as follows. The quotient measure is
compatible with the ambient Haar measure \(\mu_H\) on
\(G_1 \times G(\mathbb A_f)\) and counting measure on the rational
subgroup. The hypothesis `IsProductHaar` makes \(\mu_H\) the product
of the Haar measure \(\mu_1\) on \(G_1\), which is the measure in the
real integral, and a finite Haar measure that gives the compact open
level \(J\) volume one. This normalization matters: the finite
integral of the unit test \(1_J\) against a \(J\)-fixed vector is the
volume of \(J\) times that vector, while the Hecke unit acts as the
identity.

The proof applies the product integral formula on the fixed space.
Since \(J\) has volume one, the finite integral there equals the Hecke
coset sum weighted by the finite scale character, with no volume
factor. The finite action comparison replaces that sum by the image of
the ordinary automorphic Hecke action.
