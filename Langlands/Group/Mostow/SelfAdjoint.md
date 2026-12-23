# Self-adjoint conjugates of matrix groups without unipotent normal subgroups

The module `Langlands.Group.Mostow.SelfAdjoint` proves Mostow's theorem on self-adjoint
groups over `ℂ`, for groups given by polynomial equations in the matrix entries.

**Theorem** (`Langlands.Group.Mostow.exists_conj_star_mem`). Let `ι` be a finite type with
decidable equality. Let `H` be a connected subgroup of `GL_ι(ℂ)` cut out by polynomial equations
in the entries and the inverse entries (`IsPolynomiallyDefined H`). Suppose every normal
subgroup `N` of `H` all of whose elements `g` have `g - 1` nilpotent is trivial. Then there is
`x ∈ GL_ι(ℂ)` with `x⁻¹ g* x ∈ H` whenever `x⁻¹ g x ∈ H`. Equivalently, the conjugate
`x H x⁻¹` is stable under conjugate transpose `g ↦ g*`.

Source: G. D. Mostow, *Self-adjoint groups*, Ann. of Math. 62 (1955), 44–55, Theorem 7.1: a
complex algebraic group of matrices is self-adjoint for some positive definite Hermitian form
if and only if it is fully reducible. The theorem here takes the reductivity hypothesis (no
nontrivial unipotent normal subgroup, `H` connected). It derives the full reducibility needed
in Mostow's statement and proves the direction "fully reducible ⇒ self-adjoint". The proof
follows the closed-orbit argument of `Langlands.Group.ClosedOrbit`, not Mostow's route through
compact real forms.

## Proof

The Library theorem `Langlands.Group.ClosedOrbit.exists_conj_star_mem` gives the conclusion for
a polynomially defined `H` whose representation `ClosedOrbit.subgroupRep H` is semisimple.
That representation is right translation by `H` on polynomial functions of the entries and
inverse entries, the representation `(polyRep (rightHom ℂ ι)).comp H.subtype`. The module
proves this semisimplicity (`isSemisimpleRepresentation_subgroupRep`) by a graph construction.

1. *Graphs.* For a homomorphism `ψ : GL_ι(ℂ) → GL_κ(ℂ)` whose matrix entries are polynomials in
   the entries and inverse entries (`HasPolynomialEntries ψ`), the graph
   `graphHom ψ : h ↦ diag (h, ψ h)` maps `H` onto a subgroup of `GL_{ι ⊕ κ}(ℂ)`. This subgroup
   is polynomially defined (`isPolynomiallyDefined_map_graphHom`), connected
   (`isConnected_map_graphHom`) and has no nontrivial unipotent normal subgroup
   (`unip_map_graphHom`). Indeed, the preimage in `H` of a unipotent normal subgroup of the
   graph is normal and unipotent, since the upper left block of `diag (h, ψ h) - 1` is `h - 1`.
   So the preimage is trivial, and the subgroup is trivial because `H` maps onto the graph. By `isSemisimpleRepresentation_natRep` in
   `Langlands.Group.Mostow.NaturalSemisimple`, its defining representation is semisimple. The
   pullback to `H` is semisimple along the surjection `H → graph`
   (`isSemisimpleRepresentation_graph`, `isSemisimpleRepresentation_comp`).
2. *Kronecker powers.* For each `D`, the Kronecker power `wordHom ℂ _ D` of right translation
   has polynomial entries (`hasPolynomialEntries_word`). This is read off from the universal
   point of `GL_ι` in its coordinate ring (`universal`, `classify`).
3. *Covering.* The maps `wordMap` from `Langlands.GroupScheme.PolynomialSemisimplicity`
   intertwine these Kronecker powers with right translation on polynomials (`wordMap_mulVec`).
   Every polynomial lies in the image of one of them (`exists_wordMap_eq`). So
   `isSemisimpleRepresentation_of_cover` gives semisimplicity of right translation on
   polynomial functions.

Combining step 3 with `Langlands.Group.ClosedOrbit.exists_conj_star_mem` proves the theorem.
