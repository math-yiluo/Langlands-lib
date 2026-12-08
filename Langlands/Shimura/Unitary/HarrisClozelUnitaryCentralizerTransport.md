# Transport of unitary centralizers along conjugation

## Overview

Let `a` be a regular twisted norm in a division algebra `A` with an involution of the second kind, and suppose `a` is unitary. A unit `y` of `A` need not be unitary, yet `y⁻¹ a y` may again be unitary. The module shows that conjugation by `1 ⊗ y` still carries the unitary centralizer of `a` isomorphically onto that of `y⁻¹ a y`. It does so after any extension of scalars, and, for the rational unitary group `G₀` of a division datum, as an isomorphism of topological groups between centralizers in the norm-one adelic points. The isomorphism carries principal points exactly onto principal points.

The key fact is that the centralizer of `1 ⊗ a` in `R ⊗_E A` is commutative. Because of this, conjugation by `x` keeps unitary elements of the centralizer unitary as soon as `x⁻¹ (1 ⊗ a) x` is unitary.

## Algebra

`E` is a totally real number field and `F` a totally complex quadratic extension of `E`. `A` is a division ring that is a finite-dimensional central `F`-algebra, and `σ : SecondKindInvolution E F A` is an involution of the second kind. `δ` is a unit of `A` such that the twisted norm `a = σ.involution.twistedNorm δ` is regular over `F` (the instance `Fact (IsRegular F A a)`). `R` is any commutative `E`-algebra, `σR = σ.involution.baseChange R` is the extended involution of `R ⊗_E A`, and `aR = baseChangeUnit R a = 1 ⊗ a`.

- `commute_of_commute_baseChangeUnit σ δ R hX hY`: two elements `X`, `Y` of `R ⊗_E A` that commute with `1 ⊗ a` commute with each other.
- `units_commute_of_commute_conj σ δ R x hX hY`: for a unit `x` of `R ⊗_E A`, two units commuting with `x⁻¹ (1 ⊗ a) x` commute with each other.
- `conj_mem_unitary_of_commute σ δ R ha hx ht htc`: suppose `a` is unitary (`ha`), `x⁻¹ (1 ⊗ a) x` is unitary for `σR` (`hx`), and `t` is a unitary unit of `R ⊗_E A` (`ht`) commuting with `1 ⊗ a` (`htc`). Then `x⁻¹ t x` is unitary.
- `conj_inv_mem_unitary_of_commute σ δ R ha hx ht htc`: under `ha` and `hx`, if a unitary unit `t` commutes with `x⁻¹ (1 ⊗ a) x`, then `x t x⁻¹` is unitary.

**Proofs.** Since `a` is regular, its centralizer `C` in `A` is a field (`regularNormCentralizerField`). `baseChangeElementCentralizer` identifies `R ⊗_E C` with the centralizer of `1 ⊗ a` in `R ⊗_E A`, and `R ⊗_E C` is commutative. This gives the first statement. The second follows from the first applied to `x X x⁻¹` and `x Y x⁻¹`, which commute with `1 ⊗ a`.

For the third, write `ℓ(x) = x σR(x)` for the left Gram element `leftGram`. `conj_mem_unitary_iff_leftGram_commute` says that, for a unitary `b`, `x⁻¹ b x` is unitary if and only if `ℓ(x)` commutes with `b`. The extended norm `1 ⊗ a` is unitary (`baseChangeUnit_mem_unitary`), so `hx` says that `ℓ(x)` commutes with `1 ⊗ a`. By the first statement, `ℓ(x)` then commutes with `t`, so `x⁻¹ t x` is unitary. The fourth statement is the same argument for `x⁻¹` and the unitary element `x⁻¹ (1 ⊗ a) x`, using the second statement.

## Conjugation of centralizers in a subgroup

`M` is a topological group with continuous multiplication and `U` a subgroup of `M`. For `p ∈ U`, `twistedCentralizer (MonoidHom.id U) p` is the centralizer of `p` in `U`.

- `subgroupCentralizerConj U c hp hfwd hbwd`: let `c ∈ M` and `p, p' ∈ U` with `p' = c⁻¹ p c` (`hp`). Suppose `c⁻¹ t c ∈ U` for every `t ∈ U` commuting with `p` (`hfwd`), and `c t c⁻¹ ∈ U` for every `t ∈ U` commuting with `p'` (`hbwd`). Then `t ↦ c⁻¹ t c` is an isomorphism of topological groups from the centralizer of `p` in `U` onto the centralizer of `p'` in `U`, with inverse `t ↦ c t c⁻¹`.
- `subgroupCentralizerConj_apply_coe`: the image of `t` is `c⁻¹ t c` in `M`.

The element `c` need not lie in `U`. Both maps are continuous because multiplication in `M` is continuous and the centralizers carry the subspace topology.

## The adelic unitary group of a division datum

`D : CentralSimpleUnitaryData E F A n` is a CM datum with `A` a finite-dimensional central division algebra over `F`. `A` is also a `ℚ`-algebra compatibly with `E` and `F`, and the adèles `𝔸_E` of `E` carry a `ℚ`-algebra structure. `G₀ = D.rationalUnitaryGroupScheme` is the rational unitary group, assumed connected reductive (`hG₀`). `N₀ = normOneSubgroup ℚ G₀` is its norm-one subgroup of adelic points with the subspace topology, and `Γ₀ = rationalNormOneSubgroup ℚ G₀` is the principal subgroup. `rationalNormOneEquiv D : Γ₀ ≃* D.involution.unitary` gives the coordinates in `A` of a principal point (`HarrisClozelUnitaryTraceClasses`). `δ` is a unit with `a = D.involution.twistedNorm δ` regular over `F`.

- `unitaryCentralizerConj D hG₀ δ y hp hp'`: let `p, p' ∈ Γ₀` have coordinates `a` (`hp`) and `y⁻¹ a y` (`hp'`) for a unit `y` of `A`. This is an isomorphism of topological groups from the centralizer of `p` in `N₀` onto the centralizer of `p'` in `N₀`, induced by conjugation by `1 ⊗ y` in `𝔸_ℚ ⊗_ℚ A`.
- `mem_rational_unitaryCentralizerConj_iff D hG₀ δ y hp hp' t`: the image of `t` lies in `Γ₀` if and only if `t` does.

**Construction.** A private isomorphism of topological groups identifies `N₀` with the unitary units `U₀` of `𝔸_ℚ ⊗_ℚ A` for the extended involution. As a group isomorphism it is `D.rationalUnitaryAffinePointsEquiv` at `𝔸_ℚ`; its continuity in both directions is `unitaryAffinePointsContinuousEquiv` of `HarrisUnitaryPointTopology`. Here `𝔸_ℚ ⊗_ℚ A` carries its module topology over `𝔸_ℚ`, and `U₀` the subspace topology. For a division datum with `G₀` connected reductive, every adelic point of `G₀` has norm one (`rationalUnitaryNormOneSubgroup_eq_top`), so `N₀` is all of the adelic points. In these coordinates a principal point with coordinates `g ∈ A` becomes `1 ⊗ g`.

`twistedCentralizerEquiv` of `TwistedOrbitalEquiv` transports the centralizers of `p` and `p'` in `N₀` to centralizers in `U₀`. Between these, `unitaryCentralizerConj` is `subgroupCentralizerConj` in the units of `𝔸_ℚ ⊗_ℚ A`, with `U = U₀` and `c = 1 ⊗ y`. Its two hypotheses `hfwd` and `hbwd` are checked after the isomorphism `rationalTensorAdelesEquiv E A : 𝔸_ℚ ⊗_ℚ A ≅ 𝔸_E ⊗_E A` of `HarrisClozelUnitaryAdelicCoordinates`, which matches the two unitary groups and sends `1 ⊗ g` to `1 ⊗ g`. There they are `conj_mem_unitary_of_commute` and `conj_inv_mem_unitary_of_commute` with `R = 𝔸_E` and `x = 1 ⊗ y`. Their hypothesis `hx` holds because `y⁻¹ a y` is unitary, being the coordinates of `p'`.

**Principal points.** An element of `N₀` lies in `Γ₀` if and only if its coordinates in `𝔸_ℚ ⊗_ℚ A` are `1 ⊗ g` for a unit `g` of `A`. The forward direction holds by the description of principal points above. Conversely, pass to `𝔸_E ⊗_E A`. Since `1 ⊗ g` is unitary there, `g` is unitary by `leftGram_baseChangeUnit` and the injectivity of `A → 𝔸_E ⊗_E A`. Then `mem_rationalSubgroup_iff_unitaryAdelicEquiv` gives a rational point. The isomorphism multiplies coordinates by `(1 ⊗ y)⁻¹` on the left and `1 ⊗ y` on the right, so `1 ⊗ g` corresponds to `1 ⊗ y⁻¹ g y` and back to `1 ⊗ y g y⁻¹`.

## Origin

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), §4.2, (4.3)–(4.5), printed pp. 121–122, regroups the regular elliptic terms of the trace formula of the unitary group into stable classes. That regrouping uses the fact that the centralizers of the rational points of one stable class, here the unitary conjugates of a regular twisted norm under `Aˣ`, are isomorphic tori, so that the volumes of the quotients `(Γ₀ ∩ Z) \ Z` of these centralizers `Z` agree. This module gives the isomorphism of centralizers and the correspondence of principal points for conjugacy under `Aˣ`. It contains no measures or volumes, and it does not formalize the identification of stable conjugacy with conjugacy under `Aˣ`.
