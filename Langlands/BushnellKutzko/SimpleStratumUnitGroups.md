# Unit group inclusions and decompositions for simple strata

- `exists_endFiltration_le_simpleLattices`: the lattices defining `H¹` and `J¹` each contain a
  step of the radical filtration. In the recursion of Bushnell–Kutzko (1993), §3.1, the
  radical step can be taken deeper at each new cutoff. The centralizer summand contains the
  identity (`one_mem_simpleLattices`).
- `exists_unitFiltration_le_simpleGroups`: for a sufficiently deep unit `g`, the difference
  `g − 1` lies in both lattices. Adding the identity and using the carrier formulas gives a
  single deep unit subgroup contained in both `H¹` and `J¹`.
- `simpleJ_factors_of_group_properties`: the level-zero product of (3.1.15) writes each
  element of `J` as a relative unit times a positive-depth element of `J¹`. In the scalar
  case every element of `J` is itself a relative unit.
- `simpleJ_eq_relativeUnitFiltration_sup` rewrites the product as a subgroup equality using
  the inclusions of both factors into `J`.
