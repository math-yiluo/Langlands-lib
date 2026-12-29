# Placement and comparison in continuous degree two

This is a transport step in the splitting factor calculation for Mœglin–Waldspurger I.6.3 (13), p. 164. The two total cycles on the acting group are related to the cycles in a common Weyl action by adjoint maps. `LocalLogs.Translations` records a geometric and a dual translating element together with the two boundary equations.

`LocalLogs.transport` first replaces the dual representative by the image under the dual map. It then uses adjointness and removes the geometric boundary. The extension tests for the intermediate cochains follow by applying the degree-zero parts of the maps to the given extensions. The actual changes of representative take place in continuous Galois cohomology by `ContinuousLogChange`.

`ExtendsAlong.restriction` compares restriction of the factor set to forming the cup after restricting the complexes. It uses the restricted logarithm, the pointwise identity `cup_pull` and invariance under changing the logarithm. `ExtendsAlong.placement` then identifies the continuous class on the original complexes with the one at the reference embedding. It uses the twist to transfer the extension tests, applies transport at the twisted embedding and uses `continuous_descent` with the simple reflection tests. This calculation presumes the specified cycle representatives, period adjointness and local constancy data.
