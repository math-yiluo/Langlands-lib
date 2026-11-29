# Coefficients of admissible compact inductions

Module: `Langlands.Representation.Induction.CompactInductionCoefficients`, namespace
`Langlands.Induction`.

## Setting

`G` is a topological group, `H` an open subgroup and `Λ` a complex representation of `H`.
`π = c-Ind_H^G Λ` is the Library's compact induction `Langlands.Induction.compactInduced`
on the space `CompactFunctions H Λ` of functions `f : G → V` with `f(h g) = Λ(h) f(g)`,
smooth under right translation and supported in finitely many cosets `H g`.

For `G = GL_n(F)` with `n > 0` the module proves a support statement: if `H ∩ {g : |det g| = 1}` is
compact and `c-Ind_H^G Λ` is admissible, then the coefficients of `c-Ind_H^G Λ` against
functionals that are smooth in the dual have compact support on the determinant-unit subgroup
`{g : |det g| = 1}`. The compactness asked of `H` is weaker than "compact modulo the centre".
Admissibility is a hypothesis of the statement, and the module neither proves it nor derives
supercuspidality.

Admissibility does not follow from compactness of `H` modulo the centre. For example, take
`G = GL₂(F)`, `K = GL₂(𝒪_F)`, `H = ZK` and `Λ` trivial. The double cosets
`H diag(ϖ^m, 1) K` with `m ≥ 0` are distinct, and each is a finite union of cosets `H g`.
Their indicator functions are linearly independent `K`-fixed vectors of `c-Ind_H^G Λ`, so it is
not admissible.

The statement is used for the supercuspidality in Bushnell and Kutzko, *The admissible dual of
GL(N) via compact open subgroups* (1993), (6.2.2), printed p. 203. There `H = E^×J` and `Λ`
is an irreducible representation of `H` containing a maximal simple type. In the module
`Langlands.BushnellKutzko.MaximalSimpleTypeInductionProof`, irreducibility of
`c-Ind_H^G Λ` supplies admissibility (`isAdmissible_of_isIrreducible`), the statement here
gives the compact support, and Harish-Chandra's criterion
`Langlands.GeneralLinear.isSupercuspidal_of_compactDeterminantUnitCoefficients` (module
`Langlands.Representation.Induction.CompactInductionSupercuspidal`) turns admissibility and
compact support into supercuspidality.

Bushnell and Kutzko obtain the supercuspidality from H. Carayol, *Représentations cuspidales du
groupe linéaire*, Ann. Sci. ÉNS (4) 17 (1984), §1, Proposition 1.5, printed p. 195. Carayol's
argument for cuspidality is different, printed p. 194. An irreducible `ind_H^G σ` is
admissible by a theorem of Jacquet. By Carayol's (1.3), a coefficient of `σ` extended by zero
off `H` is a coefficient of `ind_H^G σ`, and it is compactly supported modulo the centre.

## Contents

### General topological groups

* `exists_fixed_average`: let `K` be a compact subgroup, `ℓ` a `K`-invariant linear
  functional on `CompactFunctions H Λ`, and `f` a compactly induced function. There is a
  `K`-fixed function `f'` with `ℓ f' = ℓ f` whose support lies in `supp(f) · K`: wherever
  `f'(x) ≠ 0` there is `k ∈ K` with `f(x k) ≠ 0`. `f'` is the average of `f` over `K`. The
  proof applies `Langlands.Induction.Carayol.exists_average` (module
  `Langlands.Representation.Induction.CarayolSupport`) to the line spanned by `f`, with the
  trivial representation of `K` on `ℂ` as source. That line is fixed by an open subgroup of
  `K` because `f` is smooth. The two properties of the average give the invariance of `ℓ`
  and the support bound. The second applies to the `K`-stable submodule of functions
  supported in `supp(f) · K`.
* `exists_finite_fixed`: if `H` is open and `π` is admissible, then for each open subgroup
  `K` the `K`-fixed functions are all supported in finitely many cosets `H x`. The space of
  `K`-fixed vectors is finitely generated. Each generator has finite support in
  `H \ G` (`quotientSupport_finite`). A submodule argument shows that every element of the
  span is supported in the union of these supports.
* `exists_eq_of_apply_ne_zero`: with `K` compact and `Q ⊆ H \ G` a set containing the
  supports of all `K`-fixed functions, a `K`-invariant functional `ℓ` with
  `ℓ (π g v) ≠ 0` forces `g = k⁻¹ x⁻¹ y` with `k ∈ K`, `H x ∈ Q` and `H y` in the support
  of `v`. The proof averages `π g v` over `K` (`exists_fixed_average`). The average is
  nonzero, so it does not vanish at some point `x`, and `H x ∈ Q`. The support bound gives
  `k ∈ K` with `(π g v)(x k) = v(x k g) ≠ 0`. Take `y = x k g`.

### General linear groups

Here `F` is a nonarchimedean local field, `G = GL_n(F)` and `|det|` is
`(LocalFieldData.ofInstances F).determinantNorm n`.

* `isCompact_inter_determinantNorm_eq`: if `H ∩ {|det| = 1}` is compact, then every fibre
  `H ∩ {|det| = r}` is compact. A nonempty fibre is a left translate `h₀ (H ∩ {|det| = 1})`.
* `hasCompactSupport_determinantUnit_coefficient`: let `n > 0`, let `H` be open with
  `H ∩ {|det| = 1}` compact, and let `π = c-Ind_H^G Λ` be admissible. Then for every `v` and
  every functional `ℓ` that is smooth for the dual representation, the function
  `g ↦ ℓ (π g v)` on the kernel of `|det|` has compact support.

  The proof first chooses a compact open subgroup `K` that fixes `ℓ` and lies in the kernel
  of `|det|`. It comes from
  `Langlands.AllField.GeneralLinear.BlockShape.exists_compactOpenSubgroup_hasBlockIwahoriFactorization`
  for the one-block shape, applied to the intersection of the fixer of `ℓ` with the kernel.
  Let `Q` be the finite set of cosets carrying the `K`-fixed functions
  (`exists_finite_fixed`), and `Q_v` the finite support of `v`. For a coset `q` let `c_q` be
  its representative `q.out`. If `|det g| = 1` and `ℓ (π g v) ≠ 0`, then
  `exists_eq_of_apply_ne_zero` writes `g = k⁻¹ c_q⁻¹ h c_{q'}`. Here `k ∈ K`, `q ∈ Q`,
  `q' ∈ Q_v`, `h ∈ H`, and `|det h| = |det c_q| · |det c_{q'}|⁻¹`. So the support lies in the
  finite union, over `q ∈ Q` and `q' ∈ Q_v`, of the images of
  `K × (H ∩ {|det| = |det c_q| · |det c_{q'}|⁻¹})` under
  `(k, h) ↦ k c_q⁻¹ h c_{q'}`. Each of these sets is compact
  (`isCompact_inter_determinantNorm_eq`). The kernel of `|det|` is open, hence closed, so the
  preimage of this compact set in the kernel is compact.
