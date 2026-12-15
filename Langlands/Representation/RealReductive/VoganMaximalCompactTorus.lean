import Langlands.Representation.RealReductive.Vogan.CompactTypes
import Langlands.Representation.RealReductive.CartanRootMultiplicity

/-! # Maximal abelian compact Lie subalgebras and their complexifications -/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)

private theorem compact_bracket_zero {X Y : R.realKAlgebra}
    (h : ⁅Y, ⁅X, Y⁆⁆ = 0) : ⁅X, Y⁆ = 0 := by
  have h' : ⁅(Y : R.lieAlgebra), ⁅(X : R.lieAlgebra), (Y : R.lieAlgebra)⁆⁆ = 0 :=
    congrArg Subtype.val h
  apply Subtype.ext
  by_contra hn
  have hp := R.lieAlgebraTraceForm_daggerLie_pos hn
  have hd : R.daggerLie (⁅X, Y⁆ : R.realKAlgebra) = -((⁅X, Y⁆ : R.realKAlgebra) : R.lieAlgebra) :=
    Subtype.ext (R.mem_realKAlgebra.mp (⁅X, Y⁆ : R.realKAlgebra).property)
  rw [hd, map_neg] at hp
  change 0 < -R.lieAlgebraTraceForm ⁅(X : R.lieAlgebra), (Y : R.lieAlgebra)⁆
    ⁅(X : R.lieAlgebra), (Y : R.lieAlgebra)⁆ at hp
  have he := R.lieAlgebraTraceForm_lie_left (Y : R.lieAlgebra) X
    ⁅(X : R.lieAlgebra), (Y : R.lieAlgebra)⁆
  rw [h', map_zero, ← lie_skew (Y : R.lieAlgebra) (X : R.lieAlgebra), map_neg,
    LinearMap.neg_apply, neg_zero] at he
  exact hp.ne he.symm

/-- Any commuting family in the real compact algebra lies in an abelian Cartan. -/
theorem exists_compact_cartan (s : Set R.realKAlgebra)
    (hs : ∀ X ∈ s, ∀ Y ∈ s, ⁅X, Y⁆ = 0) :
    ∃ T : LieSubalgebra ℝ R.realKAlgebra, IsLieAbelian T ∧ T.IsCartanSubalgebra ∧
      ∀ X ∈ s, X ∈ T := by
  let D := {t : Set R.realKAlgebra | ∀ X ∈ t, ∀ Y ∈ t, ⁅X, Y⁆ = 0}
  have hub : ∀ c ⊆ D, IsChain (· ⊆ ·) c → c.Nonempty → ∃ t ∈ D, ∀ r ∈ c, r ⊆ t := by
    intro c hc h _
    refine ⟨⋃₀ c, ?_, fun _ => Set.subset_sUnion_of_mem⟩
    intro X hx Y hy
    obtain ⟨a, ha, hx⟩ := Set.mem_sUnion.mp hx
    obtain ⟨b, hb, hy⟩ := Set.mem_sUnion.mp hy
    rcases h.total ha hb with hab | hba
    · exact hc hb X (hab hx) Y hy
    · exact hc ha X hx Y (hba hy)
  obtain ⟨t, hst, ht⟩ := zorn_subset_nonempty D hub s hs
  let T := LieSubalgebra.lieSpan ℝ R.realKAlgebra t
  have hab : IsLieAbelian T := LieSubalgebra.isLieAbelian_lieSpan_iff.mpr ht.prop
  refine ⟨T, hab, ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩,
    fun _ hx => LieSubalgebra.subset_lieSpan (hst hx)⟩
  intro X hx
  have he (Y) (hy : Y ∈ t) : ⁅X, Y⁆ = 0 := by
    have hY : Y ∈ T := LieSubalgebra.subset_lieSpan hy
    have hb : ⁅X, Y⁆ ∈ T := (T.mem_normalizer_iff X).mp hx Y hY
    exact R.compact_bracket_zero (congrArg Subtype.val (hab.trivial ⟨Y, hY⟩ ⟨_, hb⟩))
  have hi : insert X t ∈ D := by
    rintro Y (rfl | hy) Z (rfl | hz)
    · exact lie_self _
    · exact he _ hz
    · rw [← lie_skew, he _ hy, neg_zero]
    · exact ht.prop _ hy _ hz
  exact LieSubalgebra.subset_lieSpan (ht.le_of_ge hi (Set.subset_insert _ _) (Set.mem_insert _ _))

variable (T : LieSubalgebra ℝ R.realKAlgebra)

/-- The real compact subalgebra viewed in the full real Lie algebra. -/
def compactRealImage : Submodule ℝ R.lieAlgebra :=
  T.toSubmodule.map R.realKAlgebra.toSubmodule.subtype

theorem mem_compactRealImage (X : R.realKAlgebra) :
    (X : R.lieAlgebra) ∈ R.compactRealImage T ↔ X ∈ T := by
  constructor
  · rintro ⟨Y, hY, e⟩
    exact (show Y = X from Subtype.ext e) ▸ (show Y ∈ T from hY)
  · exact fun h => ⟨X, h, rfl⟩

private theorem compactBaseChange_lie_zero (hab : IsLieAbelian T)
    {X Y : R.complexLieAlgebra} (hx : X ∈ (R.compactRealImage T).baseChange ℂ)
    (hy : Y ∈ (R.compactRealImage T).baseChange ℂ) : ⁅X, Y⁆ = 0 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  induction a using TensorProduct.inductionOn with
  | tmul c X =>
    induction b using TensorProduct.inductionOn with
    | tmul d Y =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul]
      obtain ⟨x, hx, ex⟩ := X.property
      obtain ⟨y, hy, ey⟩ := Y.property
      change _ ⊗ₜ[ℝ] ⁅(X : R.lieAlgebra), (Y : R.lieAlgebra)⁆ = 0
      rw [← ex, ← ey]
      change (c * d) ⊗ₜ[ℝ] ⁅(x : R.lieAlgebra), (y : R.lieAlgebra)⁆ = 0
      rw [show ⁅(x : R.lieAlgebra), (y : R.lieAlgebra)⁆ = 0 from
        congrArg (fun Z : T => ((Z : R.realKAlgebra) : R.lieAlgebra))
          (hab.trivial ⟨x, hx⟩ ⟨y, hy⟩), TensorProduct.tmul_zero]
    | add _ _ h₁ h₂ =>
      have hadd (x y z : R.complexLieAlgebra) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := lie_add x y z
      rw [map_add, hadd, h₁, h₂, add_zero]
  | add _ _ h₁ h₂ => rw [map_add, add_lie, h₁, h₂, add_zero]

/-- The complexification of a real abelian compact Lie subalgebra inside `𝔨`. -/
def compactComplexification (hab : IsLieAbelian T) : LieSubalgebra ℂ R.kAlgebra where
  toSubmodule := ((R.compactRealImage T).baseChange ℂ).comap R.kAlgebra.toSubmodule.subtype
  lie_mem' := fun {X Y} hx hy => by
    change ⁅(X : R.complexLieAlgebra), (Y : R.complexLieAlgebra)⁆ ∈ (R.compactRealImage T).baseChange ℂ
    rw [R.compactBaseChange_lie_zero T hab (X := X) (Y := Y) hx hy]
    exact Submodule.zero_mem _

variable (hab : IsLieAbelian T)

theorem compactComplexification_abelian : IsLieAbelian (R.compactComplexification T hab) :=
  ⟨fun X Y => Subtype.ext (Subtype.ext (R.compactBaseChange_lie_zero T hab X.property Y.property))⟩

theorem compactTmul_mem_complexification (z : ℂ) (X : R.realKAlgebra) (hx : X ∈ T) :
    R.compactTmul z X ∈ R.compactComplexification T hab :=
  Submodule.tmul_mem_baseChange_of_mem _ ((R.mem_compactRealImage T X).mpr hx)

theorem compactComplexification_image :
    R.complexSpan (R.compactRealImage T) =
      (R.compactComplexification T hab).toSubmodule.map R.kAlgebra.toSubmodule.subtype := by
  rw [compactComplexification, Submodule.map_comap_eq]
  have he : R.complexSpan (R.compactRealImage T) = (R.compactRealImage T).baseChange ℂ := by
    rw [Submodule.baseChange_eq_span]; rfl
  rw [← he]
  symm
  apply inf_eq_right.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨X, _, rfl⟩, rfl⟩
  exact ⟨R.compactTmul 1 X, rfl⟩

private theorem coefficient_mem_baseChange (V : Submodule ℝ R.lieAlgebra) (f : ℂ →ₗ[ℝ] ℝ)
    {X : R.complexLieAlgebra} (h : X ∈ V.baseChange ℂ) : R.complexLieAlgebraCoefficient f X ∈ V := by
  obtain ⟨T, rfl⟩ := h
  induction T using TensorProduct.inductionOn with
  | tmul z X =>
    rw [LinearMap.baseChange_tmul, complexLieAlgebraCoefficient_tmul]
    exact V.smul_mem (f z) X.property
  | add T U hT hU => simpa only [map_add] using V.add_mem hT hU

/-- A real coefficient of a vector of the complex compact algebra. -/
def compactCoefficient (f : ℂ →ₗ[ℝ] ℝ) (X : R.kAlgebra) : R.realKAlgebra :=
  ⟨R.complexLieAlgebraCoefficient f X, R.coefficient_mem_baseChange _ f X.property⟩

theorem compactCoefficient_lie (f : ℂ →ₗ[ℝ] ℝ) (X : R.kAlgebra) (Y : R.realKAlgebra) :
    R.compactCoefficient f ⁅X, R.compactTmul 1 Y⁆ = ⁅R.compactCoefficient f X, Y⁆ := by
  apply Subtype.ext
  change R.complexLieAlgebraCoefficient f ⁅(X : R.complexLieAlgebra),
    (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)⁆ = ⁅R.complexLieAlgebraCoefficient f X, (Y : R.lieAlgebra)⁆
  obtain ⟨U, V, he⟩ := R.exists_eq_one_tmul_add_I_tmul X
  rw [he, add_lie, LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
    mul_one, mul_one, map_add, map_add, add_lie]
  simp only [complexLieAlgebraCoefficient_tmul, smul_lie]

theorem compactCoefficient_decomposition (X : R.kAlgebra) :
    X = R.compactTmul 1 (R.compactCoefficient Complex.reLm X) +
      R.compactTmul Complex.I (R.compactCoefficient Complex.imLm X) := by
  apply Subtype.ext
  change (X : R.complexLieAlgebra) = (1 : ℂ) ⊗ₜ[ℝ] R.complexLieAlgebraCoefficient Complex.reLm X +
    Complex.I ⊗ₜ[ℝ] R.complexLieAlgebraCoefficient Complex.imLm X
  obtain ⟨U, V, he⟩ := R.exists_eq_one_tmul_add_I_tmul X
  rw [he, map_add, map_add]
  simp only [complexLieAlgebraCoefficient_tmul]
  change _ = (1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) • U + (0 : ℝ) • V) +
    Complex.I ⊗ₜ[ℝ] ((0 : ℝ) • U + (1 : ℝ) • V)
  simp only [one_smul, zero_smul, add_zero, zero_add]

theorem compactComplexification_isCartan (ht : T.IsCartanSubalgebra) :
    (R.compactComplexification T hab).IsCartanSubalgebra := by
  let U := R.compactComplexification T hab
  have : IsLieAbelian U := R.compactComplexification_abelian T hab
  refine ⟨inferInstanceAs (LieRing.IsNilpotent U), le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro X hx
  have h (f : ℂ →ₗ[ℝ] ℝ) : R.compactCoefficient f X ∈ T := by
    rw [← ht.self_normalizing]
    apply (T.mem_normalizer_iff _).mpr
    intro Y hy
    have hm := (U.mem_normalizer_iff X).mp hx _ (R.compactTmul_mem_complexification T hab 1 Y hy)
    rw [← R.compactCoefficient_lie, ← R.mem_compactRealImage]
    exact R.coefficient_mem_baseChange _ f hm
  rw [R.compactCoefficient_decomposition X]
  exact U.add_mem (R.compactTmul_mem_complexification T hab _ _ (h _))
    (R.compactTmul_mem_complexification T hab _ _ (h _))

theorem compactComplexification_dagger {X : R.kAlgebra} (hx : X ∈ R.compactComplexification T hab) :
    ∃ Y ∈ R.compactComplexification T hab, (Y : R.complexLieAlgebra) = R.complexDagger X := by
  have hm (f : ℂ →ₗ[ℝ] ℝ) : R.compactCoefficient f X ∈ T :=
    (R.mem_compactRealImage T _).mp (R.coefficient_mem_baseChange _ f hx)
  have hd (z : ℂ) (Y : R.realKAlgebra) :
      R.complexDagger (R.compactTmul z Y) = R.compactTmul (starRingEnd ℂ z) (-Y) := by
    have he : R.daggerLie Y = -(Y : R.lieAlgebra) := Subtype.ext (R.mem_realKAlgebra.mp Y.property)
    change R.complexDagger (z ⊗ₜ[ℝ] (Y : R.lieAlgebra)) = _
    rw [R.complexDagger_tmul, he]
    rfl
  refine ⟨_, (R.compactComplexification T hab).add_mem
    (R.compactTmul_mem_complexification T hab (starRingEnd ℂ 1) _ (T.neg_mem (hm Complex.reLm)))
    (R.compactTmul_mem_complexification T hab (starRingEnd ℂ Complex.I) _ (T.neg_mem (hm Complex.imLm))), ?_⟩
  have hadd (x y : R.kAlgebra) : ((x + y : R.kAlgebra) : R.complexLieAlgebra) = (x : R.complexLieAlgebra) + y := rfl
  conv_rhs => rw [R.compactCoefficient_decomposition X, hadd, map_add, hd, hd]
  rfl

end Langlands.RealReductive.RealReductiveGroup
