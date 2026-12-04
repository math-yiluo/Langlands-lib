# The sheaf of discontinuous sections of a module sheaf

For a sheaf `F` of `R`-modules on a topological space `X`:

- `discPresheaf F` sends an open set `U` to the module of all families `(a_x)_{x ∈ U}` of germs
  `a_x` in the stalks of `F` at the points of `U`, with restriction of families (`dres`).
  `discPresheaf_isSheaf` proves the unique-gluing sheaf condition: compatible families glue
  pointwise. `disc F` is the resulting sheaf, the first term of the Godement resolution, written
  as a sheaf of families of germs rather than as a product of skyscraper sheaves.
- `disc F` is flasque: a family over an open subset extends by zero.
- `toDisc F : F ⟶ disc F` sends a section to the family of its germs. It is a monomorphism,
  because sections of a sheaf are determined by their germs (`toDisc_app_injective`).
- `discMap η : disc F ⟶ disc G` applies the stalk maps of a morphism `η : F ⟶ G` pointwise. It
  is compatible with the germ maps (`toDisc_discMap`), additive (`discMap_add`, `discMap_zero`),
  preserves identities (`discMap_id`), and vanishes on every open set on which `η` vanishes
  (`vanishesOn_discMap`).
