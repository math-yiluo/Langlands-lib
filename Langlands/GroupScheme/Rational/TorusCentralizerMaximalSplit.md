# Extending a maximal torus split by a prescribed field

`IsDerivedSubgroup.exists_maximalTorus_extension_split` starts with a connected reductive field group `M`, its actual derived subgroup `D`, and a rational maximal torus of `D`. If a field extension splits `M` and that torus, the theorem extends it to a maximal torus of `M` split by the same field. The maximal central torus of `M` lies in an actual split maximal torus after extension, so it also splits. The relative maximal torus extension theorem produces a central product isogeny from this central torus and the given derived torus. Over the extension its source is split, and its target is split by surjectivity.

`IsMaximalTorus.comp_torusCentralizer` treats a connected reductive representative of a torus centralizer. Its maximal torus contains the given central torus. Every ambient torus containing that maximal torus therefore centralizes the original torus and factors through the representative. This gives maximality in the ambient group.

Together these results implement the passage from a maximal torus of the semisimple part of the centralizer to a maximal torus of the ambient group in Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, p. 394.
