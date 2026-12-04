# Extension of scalars for orbit coefficient sheaves

Let `K → L` be a field extension, `G` a group and `ρ` a representation of `G` on a `K`-module
`W`. `baseChangeRep ρ` is the representation of `G` on `L ⊗[K] W` acting through `W`
(`(ρ g).baseChange L`).

For a basis `b` of `L` over `K` indexed by `B`, `coords b : L ⊗[K] W ≃ₗ[K] (B →₀ W)` takes
coordinates along `b` (`b.repr` on the first factor followed by
`TensorProduct.finsuppScalarLeft`). It sends `b i ⊗ w` to the family supported at `i` with
value `w` (`coords_symm_single`), and the action of `baseChangeRep ρ g` becomes `ρ g` applied
to each coordinate (`coords_baseChangeRep`).

## Sheaves

Let `G` act on a space `X` and let `p : X ⟶ Y` be constant on orbits (`hp`).
`FK p hp ρ` and `FL p hp ρ` are the coefficient sheaves `orbitSheaf` of
`LocallyConstantDescent` attached to `ρ` (over `K`) and to `baseChangeRep ρ` (over `L`): their
sections over `V` are the locally constant functions `f` on `p⁻¹ V` with
`f (g • x) = ρ g (f x)`.

- `phi p hp ρ : FK ⟶ res FL` sends a section `f` to `x ↦ 1 ⊗ f x`; here `res` is restriction
  of scalars from `L` to `K` on module sheaves (`CompactScalarExtension.res`).
- For a locally finite `B`-family `s` of sections of `FK` over `V`
  (`LocallyFiniteSum.submodule`), only finitely many members are nonzero at each point
  (`finite_support`), and `pointFamily s x : B →₀ W` collects their values at `x`.
  `sumSection b s` is the section `x ↦ (coords b).symm (pointFamily s x)` of `FL`: near any point
  it agrees with a finite sum of locally constant functions (`pointFamily_eq_sum`,
  `isLocallyConstant_sum`), and it is equivariant by `coords_baseChangeRep`.
- Conversely, `component b V t j` is the `j`-th coordinate of a section `t` of `FL`. Under the
  hypotheses that `p` is open and surjective and that two points with the same image lie in the
  same orbit, the family of these components is locally finite
  (`isLocallyFinite_component`): if `t` is constant on an open set `T` around a point of the
  fibre, then over the open set `p '' T` every value of `t` is a translate of that constant
  value, so only its finitely many nonzero coordinates can be nonzero.
- `sectionsEquiv` is the resulting `K`-linear equivalence, over each open set, between locally
  finite `B`-families of sections of `FK` and sections of `FL`; `familyIso` assembles it into an
  isomorphism of sheaves `LocallyFiniteSum.sheaf B FK ≅ res FL` (via `ObjectProperty.isoMk`).
- `familyIso_single`: on the family supported at `i` with value `f`, `familyIso` is `b i • phi`,
  since `coords_symm_single` gives `x ↦ b i ⊗ f x = b i • (1 ⊗ f x)`.

## Cohomology

`nonempty_orbitSheaf_baseChange`: if `Y` is compact Hausdorff, `p` is open and surjective, and
two points of `X` with the same image differ by an element of `G`, then for every `n` there is
an `L`-linear isomorphism
`L ⊗[K] Hⁿ(Y, orbitSheaf p ρ hp) ≃ₗ[L] Hⁿ(Y, orbitSheaf p (baseChangeRep ρ) hp)` of ordinary
sheaf cohomology. The proof applies `CompactScalarExtension.nonempty_baseChange_linearEquiv` to
`phi`, the basis `Module.Free.chooseBasis K L`, `familyIso` and `familyIso_single`.
