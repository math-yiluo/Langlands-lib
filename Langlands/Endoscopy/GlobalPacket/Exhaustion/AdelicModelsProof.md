# Realizing local models and forming the adelic actions

The theorem `adelicModels` proves `AdelicModelsStatement`. At each finite
place use total disconnectedness of the points of the affine group and
apply `SmoothFactorsStatement` to each model with the prescribed open
subgroup. Choose the completed actions and embeddings simultaneously.
Keep the archimedean actions unchanged. The fixed-space comparison gives
finite-dimensionality at every finite place. Outside the initial set the
line hypothesis gives the required normalized unit, and the zero fixed
space maps to zero. This gives `AdmissibleFactors` and the embeddings and
character identities for `LocalModels.Completes`.

Given a symmetry and a slice family, choose compatible measures using
`SliceFactorsStatement` with local Haar measures on the initial places.
Apply `SliceOperatorsStatement` to supply the local operator data at every
index of the family. The exceptional set of each restricted occurrence is
finite by definition, so `SliceActionStatement` yields a realized action.
Choice over these occurrences supplies the required family of actions.
