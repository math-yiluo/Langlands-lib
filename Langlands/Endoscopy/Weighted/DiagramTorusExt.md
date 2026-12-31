# Comparing torus maps on central and coroot cocharacters

`torus_ext_of_central_coroot` compares two homomorphisms from a split torus over a field into a separated group scheme. Given an identification of the cocharacter lattice with that of a based root datum, it suffices to compare the maps on the central cocharacters and on the coroot lattice. This allows one to use the lift from the simply connected cover for the coroot part of a shifted diagram and check the central directions separately.

The submodule `agreeingCocharacters` consists of the cocharacters factoring through the equalizer subgroup. The target is separated, so `homEqualizerSubgroup_isClosedRepresentable` gives a closed subgroup. Saturation of `cocharactersLandingIn` for a closed subgroup shows that membership of a positive multiple implies membership of the original cocharacter.

For each cocharacter the Weyl sum belongs to the central lattice by `DiagramCentersProof.norm_mem_central`. Subtracting this sum from the order of the Weyl group times the cocharacter gives an element of the coroot lattice by `sub_norm_mem_coroot`. Thus the order times the cocharacter belongs to the equalizer submodule. Saturation and generation of the split torus by cocharacters give equality on the entire torus. This argument works without an integral direct sum decomposition.
