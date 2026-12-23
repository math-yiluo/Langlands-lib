# Automorphisms of a complex matrix group fixing a maximal torus are inner: proof

The module `Langlands.Group.MatrixTorusFixingInnerProof` proves
`Langlands.Group.matrixTorusFixingInner : MatrixTorusFixingInnerStatement`.

Recall the statement. Let `G ≤ GL_n(ℂ)` be a connected, polynomially defined subgroup with no
nontrivial normal unipotent subgroup. Let `S ≤ G` be a connected, simultaneously diagonalizable
subgroup with `G ⊓ centralizer S = S`. Let `g ∈ GL_n(ℂ)` normalize `G` and commute with every
element of `S`. Then some `t ∈ S` satisfies `g y g⁻¹ = t y t⁻¹` for all `y ∈ G`. This is the
case of Conrad, *Reductive group schemes*, Corollary 1.5.3, used on the dual side. The Lean proof
works with Lie algebras and is described below. It is assembled in
`MatrixTorusFixingInner.exists_mem_conj_eq`.

## Auxiliary lemmas

- `conj u X = u X u⁻¹` on matrices, with its algebraic rules (`conj_mul`, `conj_add`,
  `conj_commutator`, `conj_inv_conj`, `conj_mul_left`, …), and `conjLinear`, its linear-map form.
  `conj_eq_self_of_commute` and `commute_of_conj_eq` relate `conj u X = X` to `u X = X u`.
- `conj_expUnit_of_commutator`: if `A V - V A = c V`, then `exp A · V · exp (-A) = e^c V`. It
  comes from `exp_mul_of_mul_eq`, which says `A V = V A'` implies `exp A · V = V · exp A'`; this
  is proved by comparing the exponential series term by term.
- Torus Lie algebra (section `Torus`, with `p` diagonalizing `S`). Conjugation by `p` makes
  every element of the Lie algebra `𝔰` of `S` diagonal (`conj_mem_offDiagZero`). The proof
  differentiates `t ↦ p exp(tX) p⁻¹`, a diagonal matrix minus `1` (`offDiagZero`,
  `mem_of_forall_expUnit_sub_one_mem`). Hence `𝔰` is abelian (`commute_of_mem`). Also, for `X ∈ 𝔰`,
  `⁅X, ⁅X, Y⁆⁆ = 0` implies `⁅X, Y⁆ = 0`, because `ad X` is diagonalizable
  (`commutator_eq_zero_of_commutator_commutator`).
- `mem_of_commutator_mem`: suppose `Y` is in the Lie algebra of `G` and `⁅X, Y⁆ ∈ 𝔰` for all
  `X ∈ 𝔰`. Since `𝔰` is abelian, `⁅X, ⁅X, Y⁆⁆ = 0`, so `⁅X, Y⁆ = 0`. Then each `exp (tY)` commutes with `S`, by
  `commute_of_forall_commute_expUnit` for the connected group `S`. So `exp (tY)` lies in
  `G ⊓ centralizer S = S`, that is, `Y ∈ 𝔰`.
- `isCartanSubalgebra_torus`: `𝔰`, viewed in the Lie algebra `𝔤` of `G`, is a Cartan
  subalgebra. It is abelian, hence nilpotent, and self-normalizing by `mem_of_commutator_mem`.
- `conjLieEquiv`: conjugation by `g` is a Lie algebra automorphism of `𝔤`
  (`conj_mem_lieAlgebra`). `derivedRestrict` restricts a Lie algebra automorphism to the derived
  ideal `⁅𝔤, 𝔤⁆`.

## The main argument

1. `𝔤` has central radical (`MatrixGroupLieAlgebra.hasCentralRadical`). So `𝔤 = 𝔷 ⊕ 𝔡`, where
   `𝔷` is the center and `𝔡 = ⁅𝔤, 𝔤⁆` has nondegenerate Killing form
   (`Langlands.Algebra.isCompl_center_derived_of_radical_eq_center`,
   `Langlands.Algebra.isKilling_derived_of_radical_eq_center`). The center lies in every Cartan
   subalgebra, hence in `𝔰`. By `Langlands.Algebra.HarishChandra.derivedCartan_isCartan`,
   `𝔧 = 𝔰 ∩ 𝔡` is a Cartan subalgebra of `𝔡`.
2. `g` commutes with `S`, hence with `𝔰` (`commute_of_commute_subgroup`). So the automorphism
   `A = Ad(g)` of `𝔤` fixes `𝔰` pointwise, and its restriction `A_𝔡` to `𝔡` fixes `𝔧`
   pointwise.
3. Take a weight basis `c` of `𝔡` for `𝔧`
   (`Langlands.Algebra.HarishChandra.CartanRootDecomposition.exists_weightBasis`) and a base `b`
   of the root system (`RootPairing.nonempty_base`). The module
   `Langlands.Algebra.HarishChandra.CartanAutomorphismRootCharacter` provides
   `h₀ = c.automorphismRootLog A_𝔡 b ∈ 𝔧`. Every root space `𝔡_α` is an eigenspace of `A_𝔡`
   (`apply_rootSpace_of_fixes`) with eigenvalue `exp (α h₀)` (`exp_root_automorphismRootLog`).
4. Put `t = exp h₀`. It lies in `S` because `h₀ ∈ 𝔰`. Conjugation by `t` fixes `𝔰` pointwise,
   since `𝔰` is abelian. On a root space, `⁅h₀, v⁆ = α(h₀) v`
   (`LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace`), so `conj_expUnit_of_commutator` gives
   `t v t⁻¹ = exp (α h₀) v = g v g⁻¹`. The weight spaces span `𝔡`
   (`LieModule.iSup_genWeightSpace_eq_top'`), and the zero weight space is `𝔧 ⊆ 𝔰`
   (`LieAlgebra.rootSpace_zero_eq`). So `g X g⁻¹ = t X t⁻¹` for all `X ∈ 𝔡`, and also for
   `X ∈ 𝔷 ⊆ 𝔰`, hence on all of `𝔤`.
5. Therefore `t⁻¹ g` commutes with every `X ∈ 𝔤`, hence with every `exp X`. As `G` is connected,
   `commute_of_forall_commute_expUnit` shows that `t⁻¹ g` commutes with every `y ∈ G`. This is
   `g y g⁻¹ = t y t⁻¹`.

Connectedness of `S` is used in `mem_of_commutator_mem`: an element commuting with the Lie
algebra of `S` commutes with `S` itself. This is what makes `𝔰` self-normalizing in `𝔤`.
Connectedness of `G` is used in the last step.
