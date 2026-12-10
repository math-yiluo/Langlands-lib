import Langlands.Representation.RealReductive.IdentityComponentRegularCharacterTransferProof
import Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeTransport

/-!
# The compact Cartan character formula on the identity component of a connected group

Let `R` be a linear real reductive group on `H` and `R.identityComponent` its structure on the
identity component `H⁰` (Wallach 1988, 2.1.1, printed p. 42). Both have the same Lie algebra
in `𝔸` (`identityComponent_lieAlgebra`). A Lie subalgebra `𝔱` of the Lie algebra of `H⁰` is
therefore also a Lie subalgebra `identityComponentSubalgebra 𝔱` of the Lie algebra of `H`, with
the same elements of `𝔸`. This module compares the objects of the compact Cartan character
formula `IsCompactCartanCharacterFormula` for `(H⁰, 𝔱)` and for `(H, 𝔱)`:

* the compact Cartan subgroups are the same subgroup of `H`
  (`identityComponentCompactCartanEquiv`), since both are defined inside the identity
  component;
* so are the normalizers in the identity components and the compact Weyl groups
  (`identityComponentCompactWeylGroupEquiv`);
* the complexified Lie algebras, their brackets, root spaces and the complexified adjoint
  actions correspond (`identityComponentComplexEquiv`);
* the spaces `𝔭` and `𝔞_G = 𝔭 ∩ 𝔷(𝔤)` have the same dimensions;
* regularity is the same (`isRegular_identityComponent_iff`).

The main result `isCompactCartanCharacterFormula_of_identityComponent`: if `H` is connected,
the formula `IsCompactCartanCharacterFormula 𝔱 λ Δ` for `R.identityComponent` and the function
`g ↦ Θ(g)` on `⁰(H⁰)` gives the formula for `R`, `𝔱` read in the Lie algebra of `H`, the
transported `λ` and `Δ`, and `g ↦ Θ(g)` on `⁰H`. Connectedness of `H` is used only to see that
an element of `⁰H` lying in `H⁰` lies in `⁰(H⁰)`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open RealReductiveGroup

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸]

namespace RealReductiveGroup

section IdentityComponentFormula

variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (R : RealReductiveGroup 𝔸 H)

/-- Every element of `H⁰` lies in the identity component of the connected group `H⁰`. -/
theorem mem_connectedComponentOfOne_identityComponent (x : Subgroup.connectedComponentOfOne H) :
    x ∈ Subgroup.connectedComponentOfOne (Subgroup.connectedComponentOfOne H) := by
  have : ConnectedSpace (Subgroup.connectedComponentOfOne H) :=
    Subtype.connectedSpace (isConnected_connectedComponent (x := (1 : H)))
  exact mem_connectedComponentOfOne_of_connectedSpace x

/-! ### The Lie algebra and its complexification -/

/-- The Lie algebra of `H⁰` is that of `H`, as real Lie algebras: the identity of `𝔸`. -/
def identityComponentLieAlgebraEquiv : R.identityComponent.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra :=
  { R.identityComponentLieEquiv with map_lie' := fun {_ _} => rfl }

@[simp] theorem coe_identityComponentLieAlgebraEquiv (X : R.identityComponent.lieAlgebra) :
    ((R.identityComponentLieAlgebraEquiv X : R.lieAlgebra) : 𝔸) = (X : 𝔸) :=
  rfl

@[simp] theorem coe_identityComponentLieAlgebraEquiv_symm (X : R.lieAlgebra) :
    ((R.identityComponentLieAlgebraEquiv.symm X : R.identityComponent.lieAlgebra) : 𝔸) =
      (X : 𝔸) :=
  rfl

/-- `Ad(g)` for `g ∈ H⁰` is the same map of the common Lie algebra for `H⁰` and for `H`. -/
theorem identityComponentLieAlgebraEquiv_adjoint (g : Subgroup.connectedComponentOfOne H)
    (X : R.identityComponent.lieAlgebra) :
    R.identityComponentLieAlgebraEquiv (R.identityComponent.adjoint g X) =
      R.adjoint (g : H) (R.identityComponentLieAlgebraEquiv X) :=
  rfl

/-- The identification of the Lie algebras preserves the centres. -/
theorem identityComponentLieEquiv_mem_center_iff (X : R.identityComponent.lieAlgebra) :
    R.identityComponentLieEquiv X ∈ LieAlgebra.center ℝ R.lieAlgebra ↔
      X ∈ LieAlgebra.center ℝ R.identityComponent.lieAlgebra := by
  have hbr : ∀ x y : R.identityComponent.lieAlgebra,
      ⁅R.identityComponentLieEquiv x, R.identityComponentLieEquiv y⁆ =
        R.identityComponentLieEquiv ⁅x, y⁆ := fun _ _ => rfl
  rw [LieAlgebra.center, LieAlgebra.center, LieModule.mem_maxTrivSubmodule,
    LieModule.mem_maxTrivSubmodule]
  constructor
  · intro h x
    apply R.identityComponentLieEquiv.injective
    rw [← hbr, h, map_zero]
  · intro h x
    rw [← R.identityComponentLieEquiv.apply_symm_apply x, hbr, h, map_zero]

/-- The spaces `𝔭` of `H⁰` and of `H` have the same dimension. -/
theorem finrank_identityComponent_pSpace :
    Module.finrank ℝ R.identityComponent.pSpace = Module.finrank ℝ R.pSpace := by
  have h : R.identityComponent.pSpace.map
      (R.identityComponentLieEquiv : R.identityComponent.lieAlgebra →ₗ[ℝ] R.lieAlgebra) =
      R.pSpace := by
    ext Y
    rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap]
    exact Iff.rfl
  rw [← h, LinearEquiv.finrank_map_eq]

/-- The split central parts `𝔞_G = 𝔭 ∩ 𝔷(𝔤)` of `H⁰` and of `H` have the same dimension. -/
theorem finrank_identityComponent_lieSplitComponent :
    Module.finrank ℝ R.identityComponent.lieSplitComponent =
      Module.finrank ℝ R.lieSplitComponent := by
  have h : R.identityComponent.lieSplitComponent.map
      (R.identityComponentLieEquiv : R.identityComponent.lieAlgebra →ₗ[ℝ] R.lieAlgebra) =
      R.lieSplitComponent := by
    ext Y
    rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, mem_lieSplitComponent,
      mem_lieSplitComponent]
    refine and_congr Iff.rfl ?_
    rw [← R.identityComponentLieEquiv_mem_center_iff]
    exact Iff.rfl
  rw [← h, LinearEquiv.finrank_map_eq]

/-- The complexified Lie algebras of `H⁰` and of `H`: the base change to `ℂ` of the
identification of the real Lie algebras. -/
def identityComponentComplexEquiv :
    R.identityComponent.complexLieAlgebra ≃ₗ[ℂ] R.complexLieAlgebra :=
  LinearEquiv.baseChange ℝ ℂ _ _ R.identityComponentLieEquiv

@[simp] theorem identityComponentComplexEquiv_tmul (a : ℂ) (X : R.identityComponent.lieAlgebra) :
    R.identityComponentComplexEquiv (a ⊗ₜ X) = a ⊗ₜ R.identityComponentLieAlgebraEquiv X :=
  rfl

/-- The identification of the complexified Lie algebras respects the bracket. -/
theorem identityComponentComplexEquiv_lie (x y : R.identityComponent.complexLieAlgebra) :
    R.identityComponentComplexEquiv ⁅x, y⁆ =
      ⁅R.identityComponentComplexEquiv x, R.identityComponentComplexEquiv y⁆ := by
  have key : ∀ z : R.identityComponent.complexLieAlgebra, R.identityComponentComplexEquiv z =
      LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ)
        (R.identityComponentLieAlgebraEquiv :
          R.identityComponent.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra) z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a X => rfl
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  rw [key, key, key]
  exact LieHom.map_lie _ _ _

/-- The identification of the complexified Lie algebras intertwines the complexified adjoint
actions of `g ∈ H⁰`. -/
theorem identityComponentComplexEquiv_complexAdjoint (g : Subgroup.connectedComponentOfOne H)
    (Y : R.identityComponent.complexLieAlgebra) :
    R.identityComponentComplexEquiv (R.identityComponent.complexAdjoint g Y) =
      R.complexAdjoint (g : H) (R.identityComponentComplexEquiv Y) := by
  induction Y using TensorProduct.inductionOn with
  | tmul a X =>
    simp only [complexAdjoint_tmul, identityComponentComplexEquiv_tmul,
      identityComponentLieAlgebraEquiv_adjoint]
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### Lie subalgebras of the identity component -/

variable (𝔱 : LieSubalgebra ℝ R.identityComponent.lieAlgebra)

/-- A Lie subalgebra `𝔱` of the Lie algebra of `H⁰`, read as a Lie subalgebra of the Lie algebra
of `H` (the same elements of `𝔸`). -/
def identityComponentSubalgebra : LieSubalgebra ℝ R.lieAlgebra :=
  𝔱.comap (R.identityComponentLieAlgebraEquiv.symm :
    R.lieAlgebra →ₗ⁅ℝ⁆ R.identityComponent.lieAlgebra)

theorem mem_identityComponentSubalgebra {Y : R.lieAlgebra} :
    Y ∈ R.identityComponentSubalgebra 𝔱 ↔ R.identityComponentLieAlgebraEquiv.symm Y ∈ 𝔱 :=
  LieSubalgebra.mem_comap _ _

/-- `𝔱` and `identityComponentSubalgebra 𝔱` as real vector spaces. -/
def identityComponentSubalgebraEquiv : 𝔱 ≃ₗ[ℝ] R.identityComponentSubalgebra 𝔱 where
  toFun X := ⟨R.identityComponentLieAlgebraEquiv X, by
    rw [mem_identityComponentSubalgebra, LieEquiv.symm_apply_apply]
    exact X.2⟩
  invFun Y := ⟨R.identityComponentLieAlgebraEquiv.symm Y, Y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem coe_identityComponentSubalgebraEquiv (X : 𝔱) :
    (((R.identityComponentSubalgebraEquiv 𝔱 X : R.identityComponentSubalgebra 𝔱) :
      R.lieAlgebra) : 𝔸) = ((X : R.identityComponent.lieAlgebra) : 𝔸) :=
  rfl

@[simp] theorem coe_identityComponentSubalgebraEquiv_symm
    (Y : R.identityComponentSubalgebra 𝔱) :
    ((((R.identityComponentSubalgebraEquiv 𝔱).symm Y : 𝔱) : R.identityComponent.lieAlgebra) :
      𝔸) = ((Y : R.lieAlgebra) : 𝔸) :=
  rfl

/-- `𝔱` and `identityComponentSubalgebra 𝔱` as real Lie algebras. -/
def identityComponentSubalgebraLieEquiv : 𝔱 ≃ₗ⁅ℝ⁆ R.identityComponentSubalgebra 𝔱 :=
  { R.identityComponentSubalgebraEquiv 𝔱 with map_lie' := fun {_ _} => rfl }

/-- A Cartan subalgebra of the Lie algebra of `H⁰` is a Cartan subalgebra of the Lie algebra
of `H`: nilpotency passes through the isomorphism of Lie algebras, and the normalizers
correspond because the bracket is the commutator of `𝔸` for both. -/
theorem isCartanSubalgebra_identityComponentSubalgebra
    (h : R.identityComponent.IsCartanSubalgebra 𝔱) :
    R.IsCartanSubalgebra (R.identityComponentSubalgebra 𝔱) := by
  have h' : 𝔱.IsCartanSubalgebra := h
  refine ⟨(R.identityComponentSubalgebraLieEquiv 𝔱).nilpotent_iff_equiv_nilpotent.1
    h'.nilpotent, ?_⟩
  ext Y
  rw [LieSubalgebra.mem_normalizer_iff, R.mem_identityComponentSubalgebra]
  constructor
  · intro hY
    have hn : R.identityComponentLieAlgebraEquiv.symm Y ∈ 𝔱.normalizer := by
      rw [LieSubalgebra.mem_normalizer_iff]
      intro X hX
      have hX' : R.identityComponentLieAlgebraEquiv X ∈ R.identityComponentSubalgebra 𝔱 := by
        rw [R.mem_identityComponentSubalgebra, LieEquiv.symm_apply_apply]
        exact hX
      have := hY _ hX'
      rw [R.mem_identityComponentSubalgebra] at this
      exact this
    rwa [h'.self_normalizing] at hn
  · intro hY X hX
    rw [R.mem_identityComponentSubalgebra] at hX ⊢
    have hn : R.identityComponentLieAlgebraEquiv.symm Y ∈ 𝔱.normalizer := by
      rw [h'.self_normalizing]
      exact hY
    exact (LieSubalgebra.mem_normalizer_iff _ _).1 hn _ hX

/-- A compact Cartan subalgebra of the Lie algebra of `H⁰` is a compact Cartan subalgebra of
the Lie algebra of `H`: the involution `†` of `𝔸` is the same for both structures. -/
theorem isCompactCartan_identityComponentSubalgebra
    (h : R.identityComponent.IsCompactCartan 𝔱) :
    R.IsCompactCartan (R.identityComponentSubalgebra 𝔱) := by
  refine ⟨R.isCartanSubalgebra_identityComponentSubalgebra 𝔱 h.1, fun Y hY => ?_⟩
  have hK := h.2 ((R.mem_identityComponentSubalgebra 𝔱).1 hY)
  rw [mem_realKAlgebra] at hK ⊢
  exact hK

/-! ### Compact Cartan subgroups and compact Weyl groups -/

/-- `x ∈ H⁰` lies in the compact Cartan subgroup of `𝔱` for `H⁰` if and only if it lies in the
compact Cartan subgroup of `𝔱` for `H`. -/
theorem identityComponent_mem_compactCartanSubgroup_iff (x : Subgroup.connectedComponentOfOne H) :
    x ∈ R.identityComponent.compactCartanSubgroup 𝔱 ↔
      (x : H) ∈ R.compactCartanSubgroup (R.identityComponentSubalgebra 𝔱) := by
  rw [mem_compactCartanSubgroup, mem_compactCartanSubgroup]
  refine ⟨fun h => ⟨x.2, fun Y hY => ?_⟩,
    fun h => ⟨mem_connectedComponentOfOne_identityComponent x, fun X hX => ?_⟩⟩
  · have hY' := h.2 _ ((R.mem_identityComponentSubalgebra 𝔱).1 hY)
    have := congrArg R.identityComponentLieAlgebraEquiv hY'
    rwa [identityComponentLieAlgebraEquiv_adjoint, LieEquiv.apply_symm_apply] at this
  · have hX' := h.2 (R.identityComponentLieAlgebraEquiv X) (by
      rw [mem_identityComponentSubalgebra, LieEquiv.symm_apply_apply]
      exact hX)
    rw [← identityComponentLieAlgebraEquiv_adjoint] at hX'
    exact R.identityComponentLieAlgebraEquiv.injective hX'

/-- **The compact Cartan subgroups of `𝔱` for `H⁰` and for `H` are the same subgroup of `H`.** -/
def identityComponentCompactCartanEquiv :
    R.identityComponent.compactCartanSubgroup 𝔱 ≃*
      R.compactCartanSubgroup (R.identityComponentSubalgebra 𝔱) where
  toFun b := ⟨((b : Subgroup.connectedComponentOfOne H) : H),
    (R.identityComponent_mem_compactCartanSubgroup_iff 𝔱 b).1 b.2⟩
  invFun b := ⟨⟨b, (R.mem_compactCartanSubgroup.1 b.2).1⟩,
    (R.identityComponent_mem_compactCartanSubgroup_iff 𝔱 _).2 b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The inverse identification of the compact Cartan subgroups is continuous. -/
theorem continuous_identityComponentCompactCartanEquiv_symm :
    Continuous (R.identityComponentCompactCartanEquiv 𝔱).symm :=
  ((continuous_subtype_val.subtype_mk _).subtype_mk _ : Continuous fun
    b : R.compactCartanSubgroup (R.identityComponentSubalgebra 𝔱) =>
      (⟨⟨b, (R.mem_compactCartanSubgroup.1 b.2).1⟩,
        (R.identityComponent_mem_compactCartanSubgroup_iff 𝔱 _).2 b.2⟩ :
        R.identityComponent.compactCartanSubgroup 𝔱))

/-- `n ∈ H⁰` normalizes the compact Cartan subgroup of `𝔱` for `H⁰` if and only if it normalizes
that for `H`. -/
theorem identityComponent_mem_weylNormalizer_iff (n : Subgroup.connectedComponentOfOne H) :
    n ∈ weylNormalizer (Subgroup.connectedComponentOfOne (Subgroup.connectedComponentOfOne H))
        (R.identityComponent.compactCartanSubgroup 𝔱) ↔
      (n : H) ∈ weylNormalizer (Subgroup.connectedComponentOfOne H)
        (R.compactCartanSubgroup (R.identityComponentSubalgebra 𝔱)) := by
  simp only [weylNormalizer, Subgroup.mem_inf, Subgroup.mem_normalizer_iff]
  have hB := R.identityComponent_mem_compactCartanSubgroup_iff 𝔱
  constructor
  · rintro ⟨-, hN⟩
    refine ⟨n.2, fun h => ?_⟩
    by_cases hh : h ∈ Subgroup.connectedComponentOfOne H
    · have := hN ⟨h, hh⟩
      rw [hB, hB, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv] at this
      exact this
    · constructor
      · intro hb
        exact absurd (R.mem_compactCartanSubgroup.1 hb).1 hh
      · intro hb
        exfalso
        apply hh
        have h1 := (R.mem_compactCartanSubgroup.1 hb).1
        have heq : h = (n : H)⁻¹ * ((n : H) * h * (n : H)⁻¹) * (n : H) := by group
        rw [heq]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ n.2) h1) n.2
  · rintro ⟨-, hN⟩
    refine ⟨mem_connectedComponentOfOne_identityComponent n, fun h => ?_⟩
    rw [hB, hB, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    exact hN h

/-- The normalizers of the compact Cartan subgroups of `𝔱` in the identity components of `H⁰` and
of `H` are the same subgroup of `H`. -/
def identityComponentWeylNormalizerEquiv :
    weylNormalizer (Subgroup.connectedComponentOfOne (Subgroup.connectedComponentOfOne H))
        (R.identityComponent.compactCartanSubgroup 𝔱) ≃*
      weylNormalizer (Subgroup.connectedComponentOfOne H)
        (R.compactCartanSubgroup (R.identityComponentSubalgebra 𝔱)) where
  toFun n := ⟨((n : Subgroup.connectedComponentOfOne H) : H),
    (R.identityComponent_mem_weylNormalizer_iff 𝔱 n).1 n.2⟩
  invFun n := ⟨⟨n, (Subgroup.mem_inf.1 n.2).1⟩,
    (R.identityComponent_mem_weylNormalizer_iff 𝔱 _).2 n.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The identification of the normalizers maps centralizer to centralizer. -/
theorem identityComponentWeylNormalizerEquiv_ker :
    Subgroup.map (R.identityComponentWeylNormalizerEquiv 𝔱 : _ →* _)
        (weylConjugation
          (Subgroup.connectedComponentOfOne (Subgroup.connectedComponentOfOne H))
          (R.identityComponent.compactCartanSubgroup 𝔱)).ker =
      (weylConjugation (Subgroup.connectedComponentOfOne H)
        (R.compactCartanSubgroup (R.identityComponentSubalgebra 𝔱))).ker := by
  rw [weylConjugation_ker, weylConjugation_ker]
  ext n
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_subgroupOf] at hm
    rw [Subgroup.mem_subgroupOf]
    obtain ⟨-, hm⟩ := Subgroup.mem_inf.1 hm
    refine Subgroup.mem_inf.2 ⟨(m : Subgroup.connectedComponentOfOne H).2,
      Subgroup.mem_centralizer_iff.2 fun h hh => ?_⟩
    have hh' := (R.mem_compactCartanSubgroup.1 hh).1
    have := Subgroup.mem_centralizer_iff.1 hm ⟨h, hh'⟩
      ((R.identityComponent_mem_compactCartanSubgroup_iff 𝔱 _).2 hh)
    exact congrArg Subtype.val this
  · intro hn
    refine ⟨(R.identityComponentWeylNormalizerEquiv 𝔱).symm n, ?_, MulEquiv.apply_symm_apply _ _⟩
    rw [Subgroup.mem_subgroupOf] at hn
    rw [SetLike.mem_coe, Subgroup.mem_subgroupOf]
    obtain ⟨-, hn⟩ := Subgroup.mem_inf.1 hn
    refine Subgroup.mem_inf.2 ⟨mem_connectedComponentOfOne_identityComponent _,
      Subgroup.mem_centralizer_iff.2 fun h hh => ?_⟩
    apply Subtype.ext
    exact Subgroup.mem_centralizer_iff.1 hn (h : H)
      ((R.identityComponent_mem_compactCartanSubgroup_iff 𝔱 h).1 hh)

/-- **The compact Weyl groups of `𝔱` for `H⁰` and for `H` are isomorphic**, through the
identification of the normalizers. -/
def identityComponentCompactWeylGroupEquiv :
    R.identityComponent.compactWeylGroup 𝔱 ≃*
      R.compactWeylGroup (R.identityComponentSubalgebra 𝔱) :=
  QuotientGroup.congr _ _ (R.identityComponentWeylNormalizerEquiv 𝔱)
    (R.identityComponentWeylNormalizerEquiv_ker 𝔱)

theorem identityComponentCompactWeylGroupEquiv_mk
    (n : weylNormalizer (Subgroup.connectedComponentOfOne (Subgroup.connectedComponentOfOne H))
      (R.identityComponent.compactCartanSubgroup 𝔱)) :
    R.identityComponentCompactWeylGroupEquiv 𝔱 (QuotientGroup.mk n) =
      QuotientGroup.mk (R.identityComponentWeylNormalizerEquiv 𝔱 n) :=
  QuotientGroup.congr_mk _ _ _ _ n

/-! ### The character formula -/

/-- **The compact Cartan character formula passes from the identity component to a connected
group.** Let `H` be connected, `𝔱` a Lie subalgebra of the Lie algebra of `H⁰`, `λ` a form and
`Δ` a set of forms on `𝔱`, and `Θ` a function on `H`. If `g ↦ Θ(g)` on `⁰(H⁰)` satisfies
`IsCompactCartanCharacterFormula 𝔱 λ Δ` for `R.identityComponent`, then `g ↦ Θ(g)` on `⁰H`
satisfies `IsCompactCartanCharacterFormula` for `R`, the subalgebra `𝔱` read in the Lie algebra
of `H` (`identityComponentSubalgebra 𝔱`), the form `λ` and the forms of `Δ` read on it. -/
theorem isCompactCartanCharacterFormula_of_identityComponent [ConnectedSpace H]
    (lam : 𝔱 →ₗ[ℝ] ℂ) (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (Θ : H → ℂ)
    (h : R.identityComponent.IsCompactCartanCharacterFormula 𝔱 lam Δ
      (fun g => Θ ((g : Subgroup.connectedComponentOfOne H) : H))) :
    R.IsCompactCartanCharacterFormula (R.identityComponentSubalgebra 𝔱)
      (lam.comp ((R.identityComponentSubalgebraEquiv 𝔱).symm :
        R.identityComponentSubalgebra 𝔱 →ₗ[ℝ] 𝔱))
      ((·.comp ((R.identityComponentSubalgebraEquiv 𝔱).symm :
        R.identityComponentSubalgebra 𝔱 →ₗ[ℝ] 𝔱)) '' Δ)
      (fun g => Θ (g : H)) := by
  obtain ⟨ξ, d, ζ, hξc, hξd, hζ, hΘ⟩ := h
  set E𝔱 := R.identityComponentSubalgebraEquiv 𝔱 with hE𝔱
  set eB := R.identityComponentCompactCartanEquiv 𝔱 with heB
  set eN := R.identityComponentWeylNormalizerEquiv 𝔱 with heN
  set eW := R.identityComponentCompactWeylGroupEquiv 𝔱 with heW
  have hcomp : ∀ α : 𝔱 →ₗ[ℝ] ℂ,
      (α.comp (E𝔱.symm : R.identityComponentSubalgebra 𝔱 →ₗ[ℝ] 𝔱)).comp
        (E𝔱 : 𝔱 →ₗ[ℝ] R.identityComponentSubalgebra 𝔱) = α := fun α => by
    ext X
    simp
  have hinj : Set.InjOn
      (·.comp (E𝔱.symm : R.identityComponentSubalgebra 𝔱 →ₗ[ℝ] 𝔱)) Δ := by
    intro α _ β _ hαβ
    rw [← hcomp α, ← hcomp β]
    exact congrArg (fun γ => γ.comp (E𝔱 : 𝔱 →ₗ[ℝ] R.identityComponentSubalgebra 𝔱)) hαβ
  refine ⟨fun w => (ξ (eW.symm w)).comp eB.symm.toMonoidHom, fun w => d (eW.symm w),
    fun α => (ζ (α.comp (E𝔱 : 𝔱 →ₗ[ℝ] R.identityComponentSubalgebra 𝔱))).comp
      eB.symm.toMonoidHom, ?_, ?_, ?_, ?_⟩
  · intro w
    exact (hξc _).comp (R.continuous_identityComponentCompactCartanEquiv_symm 𝔱)
  · intro n₁ hn₁ hn₁'
    set n := eN.symm n₁ with hn_def
    have hmk : eW.symm (QuotientGroup.mk n₁) = QuotientGroup.mk n := by
      rw [MulEquiv.symm_apply_eq, heW, identityComponentCompactWeylGroupEquiv_mk, hn_def,
        MulEquiv.apply_symm_apply]
    have key : ∀ (g : Subgroup.connectedComponentOfOne H) (X : R.identityComponent.lieAlgebra),
        R.identityComponentLieAlgebraEquiv.symm
          (R.adjoint (g : H) (R.identityComponentLieAlgebraEquiv X)) =
        R.identityComponent.adjoint g X := fun _ _ => rfl
    have hn : ∀ X ∈ 𝔱.toSubmodule,
        R.identityComponent.adjoint (n : Subgroup.connectedComponentOfOne H) X ∈
          𝔱.toSubmodule := by
      intro X hX
      have hEX : R.identityComponentLieAlgebraEquiv X ∈
          (R.identityComponentSubalgebra 𝔱).toSubmodule := by
        show _ ∈ R.identityComponentSubalgebra 𝔱
        rw [mem_identityComponentSubalgebra, LieEquiv.symm_apply_apply]
        exact hX
      have h1 : R.identityComponentLieAlgebraEquiv.symm
          (R.adjoint ((n : Subgroup.connectedComponentOfOne H) : H)
            (R.identityComponentLieAlgebraEquiv X)) ∈ 𝔱 :=
        (R.mem_identityComponentSubalgebra 𝔱).1 (hn₁ _ hEX)
      rw [key] at h1
      exact h1
    have hn' : ∀ X ∈ 𝔱,
        R.identityComponent.adjoint (n : Subgroup.connectedComponentOfOne H)⁻¹ X ∈ 𝔱 := by
      intro X hX
      have hEX : R.identityComponentLieAlgebraEquiv X ∈ R.identityComponentSubalgebra 𝔱 := by
        rw [mem_identityComponentSubalgebra, LieEquiv.symm_apply_apply]
        exact hX
      have h1 : R.identityComponentLieAlgebraEquiv.symm
          (R.adjoint (((n : Subgroup.connectedComponentOfOne H)⁻¹ :
            Subgroup.connectedComponentOfOne H) : H)
            (R.identityComponentLieAlgebraEquiv X)) ∈ 𝔱 :=
        (R.mem_identityComponentSubalgebra 𝔱).1 (hn₁' _ hEX)
      rw [key] at h1
      exact h1
    obtain ⟨hdiff, hdet⟩ := hξd n hn hn'
    refine ⟨?_, ?_⟩
    · intro Y b hb
      rw [MonoidHom.comp_apply, hmk]
      have hb' : ((eB.symm b : R.identityComponent.compactCartanSubgroup 𝔱) :
          Subgroup.connectedComponentOfOne H) =
          R.identityComponent.exp ((E𝔱.symm Y : 𝔱) : R.identityComponent.lieAlgebra) := by
        apply Subtype.ext
        rw [coe_identityComponent_exp]
        exact hb
      rw [MulEquiv.coe_toMonoidHom, hdiff _ _ hb']
      congr 1
      rw [LinearMap.sub_apply, LinearMap.sub_apply, rho_image_comp_of_surjective _
        E𝔱.symm.surjective, LinearMap.comp_apply, weylAct_apply, weylAct_apply,
        LinearMap.comp_apply]
      rfl
    · beta_reduce
      rw [hmk, hdet]
      let F : 𝔱.toSubmodule ≃ₗ[ℝ] (R.identityComponentSubalgebra 𝔱).toSubmodule := E𝔱
      have hconj : (R.adjoint (n₁ : H)).toLinearMap.restrict hn₁ =
          (F : 𝔱.toSubmodule →ₗ[ℝ] (R.identityComponentSubalgebra 𝔱).toSubmodule) ∘ₗ
            (R.identityComponent.adjoint
              (n : Subgroup.connectedComponentOfOne H)).toLinearMap.restrict hn ∘ₗ
            (F.symm : (R.identityComponentSubalgebra 𝔱).toSubmodule →ₗ[ℝ] 𝔱.toSubmodule) :=
        LinearMap.ext fun _ => rfl
      rw [hconj, LinearMap.det_conj]
  · intro α₁ hα₁ b Y₁ hY₁
    obtain ⟨α, hα, rfl⟩ := hα₁
    rw [MonoidHom.comp_apply, hcomp α, MulEquiv.coe_toMonoidHom]
    have hY : R.identityComponentComplexEquiv.symm Y₁ ∈
        R.identityComponent.rootSpace 𝔱 (-α) := by
      rw [mem_rootSpace] at hY₁ ⊢
      intro X
      apply R.identityComponentComplexEquiv.injective
      rw [identityComponentComplexEquiv_lie, LinearEquiv.map_smul,
        identityComponentComplexEquiv_tmul, LinearEquiv.apply_symm_apply]
      have := hY₁ (E𝔱 X)
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply] at this ⊢
      exact this
    have h1 := congrArg R.identityComponentComplexEquiv (hζ α hα (eB.symm b) _ hY)
    rw [identityComponentComplexEquiv_complexAdjoint, LinearEquiv.map_smul,
      LinearEquiv.apply_symm_apply] at h1
    exact h1
  · intro g hg hreg
    have hg0 : (⟨(g : H), (R.mem_compactCartanSubgroup.1 hg).1⟩ :
        Subgroup.connectedComponentOfOne H) ∈ R.identityComponent.zeroGroup := by
      intro χ hχ
      exact g.2 (χ.comp (identityComponentContinuousMulEquiv (H := H)).symm.toMulEquiv.toMonoidHom)
        (hχ.comp (identityComponentContinuousMulEquiv (H := H)).symm.continuous)
    set g' : R.identityComponent.zeroGroup := ⟨_, hg0⟩ with hg'_def
    have hg' : (g' : Subgroup.connectedComponentOfOne H) ∈
        R.identityComponent.compactCartanSubgroup 𝔱 :=
      (R.identityComponent_mem_compactCartanSubgroup_iff 𝔱 _).2 hg
    have hreg' : R.identityComponent.IsRegular (g' : Subgroup.connectedComponentOfOne H) :=
      (R.isRegular_identityComponent_iff _).2 hreg
    have hkey := hΘ g' hg' hreg'
    rw [finrank_identityComponent_pSpace, finrank_identityComponent_lieSplitComponent] at hkey
    have hb : eB.symm ⟨g, hg⟩ = ⟨g', hg'⟩ := rfl
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hb]
    rw [finprod_mem_image hinj]
    simp only [hcomp]
    rw [show (∑ᶠ w, d (eW.symm w) * ((ξ (eW.symm w) ⟨g', hg'⟩ : ℂˣ) : ℂ)) =
        ∑ᶠ w, d w * ((ξ w ⟨g', hg'⟩ : ℂˣ) : ℂ) from
      finsum_comp_equiv eW.symm.toEquiv (f := fun w => d w * ((ξ w ⟨g', hg'⟩ : ℂˣ) : ℂ))]
    exact hkey

end IdentityComponentFormula

end RealReductiveGroup

end Langlands.RealReductive
