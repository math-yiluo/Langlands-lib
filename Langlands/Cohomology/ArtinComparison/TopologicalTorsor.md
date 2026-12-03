# Torsor sections on the local-homeomorphism site

For an action on a local homeomorphism over a space, `FibresSimplyTransitive`
asserts that any two points in a common fibre are related by a unique deck
transformation. For each object mapping to the cover, the graphs of the
translated maps jointly cover its product with the cover over the base
space. Two graphs with distinct labels can meet only over an empty domain.
For a commutative ring `R`, the sheaf condition identifies sections of an
`R`-module sheaf on this product with the product of the sections along the
graphs, as expressed by `topologicalTorsorSectionSplitting`.

Let `X` be a scheme locally of finite type over `ℂ`, and let `Y` be a
finite geometric torsor on its small étale site in the sense of
`IsFiniteGeometricTorsor`. Its image under `classicalSiteMap X` has a
simply transitive deck action on each fibre and a surjective structure map.
Points in a fibre are relative complex-valued points whose composites to
`X` agree. Applying the geometric torsor property to them proves
`classicalAction_fibresSimplyTransitive`. For `classicalAction_surjective`,
choose a scheme point above the given complex point and apply étale
lifting over the separably closed field `ℂ`.
