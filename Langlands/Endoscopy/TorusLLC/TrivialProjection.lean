import Langlands.Endoscopy.TorusLLC.SplitCharacters

/-! # Character correspondence for split tori with trivial Weil projection -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover Multiplicative

set_option backward.isDefEq.respectTransparency false

variable {Γ M : Type} [Group Γ] [AddCommGroup M] (ρ : Representation ℤ Γ M)

private theorem trivial_apply {W : Type} [Group W] [TopologicalSpace W]
    [TopologicalSpace Γ] (w : W) : (1 : W →ₜ* Γ) w = 1 := rfl

section Coordinates

variable {W : Type} [Group W] [TopologicalSpace W]

private theorem continuous_coordinate (m : M) :
    Continuous (fun a => AnalyticDual.coordinates ρ a m) :=
  (continuous_apply m).comp (continuous_induced_dom (f := AnalyticDual.coordinates ρ))

variable [TopologicalSpace Γ]

/-- The continuous scalar character read from a cocycle at a lattice element. -/
def scalarCharacter (z : ordinaryCocycles ρ (1 : W →ₜ* Γ)) (m : M) : W →ₜ* ℂˣ where
  toFun w := AnalyticDual.coordinates ρ (z.val w) m
  map_one' := by
    have h := z.property 1 1
    simp only [mul_one, trivial_apply, one_smul] at h
    have h1 : z.val 1 = 1 := by
      apply mul_left_cancel (a := z.val 1)
      rw [← h, mul_one]
    rw [h1, map_one]
    rfl
  map_mul' w v := by
    rw [z.property w v, trivial_apply, one_smul, map_mul]
    rfl
  continuous_toFun := (continuous_coordinate ρ m).comp z.val.continuous

/-- For the trivial projection, transposing the two arguments gives a family
of continuous scalar characters, additive in the lattice argument. -/
def scalarFamily (z : ordinaryCocycles ρ (1 : W →ₜ* Γ)) :
    M →+ Additive (W →ₜ* ℂˣ) where
  toFun m := Additive.ofMul (scalarCharacter ρ z m)
  map_zero' := by
    apply Additive.toMul.injective
    apply ContinuousMonoidHom.ext
    exact fun w => map_one (AnalyticDual.character ρ (z.val w))
  map_add' m n := by
    apply Additive.toMul.injective
    apply ContinuousMonoidHom.ext
    exact fun w => map_mul (AnalyticDual.character ρ (z.val w)) (ofAdd m) (ofAdd n)

private def dualOfFamily (b : M →+ Additive (W →ₜ* ℂˣ)) (w : W) : AnalyticDual ρ :=
  (AnalyticDual.character ρ).symm
    { toFun m := (b m.toAdd).toMul w
      map_one' := by rw [toAdd_one, map_zero]; rfl
      map_mul' := by intros; rw [toAdd_mul, map_add]; rfl }

/-- Assemble a continuous cocycle from its scalar characters. -/
def cocycleOfFamily (b : M →+ Additive (W →ₜ* ℂˣ)) : ordinaryCocycles ρ (1 : W →ₜ* Γ) := by
  refine ⟨⟨dualOfFamily ρ b, continuous_induced_rng.mpr (continuous_pi fun m =>
    (b m).toMul.continuous)⟩, ?_⟩
  intro w v
  rw [trivial_apply, one_smul]
  apply (AnalyticDual.character ρ).injective
  apply MonoidHom.ext
  exact fun m => map_mul (b m.toAdd).toMul w v

theorem cocycleOfFamily_apply (b : M →+ Additive (W →ₜ* ℂˣ)) (w : W) (m : M) :
    AnalyticDual.coordinates ρ ((cocycleOfFamily ρ b).val w) m = (b m).toMul w := rfl

private theorem unitary_of_bounded (χ : W →ₜ* ℂˣ) {C : ℝ} (h : ∀ w, ‖(χ w : ℂ)‖ ≤ C)
    (w : W) : ‖(χ w : ℂ)‖ = 1 := by
  have hle (v : W) : ‖(χ v : ℂ)‖ ≤ 1 := by
    by_contra! hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hlt
    have := h (v ^ n)
    rw [map_pow, Units.val_pow_eq_pow_val, norm_pow] at this
    exact hn.not_ge this
  refine le_antisymm (hle w) ?_
  calc
    1 = ‖(χ w : ℂ)‖ * ‖(χ w⁻¹ : ℂ)‖ := by
      rw [← norm_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, norm_one]
    _ ≤ ‖(χ w : ℂ)‖ := mul_le_of_le_one_right (norm_nonneg _) (hle _)

omit [TopologicalSpace Γ] in
private theorem compact_unitary_coordinates :
    ∃ U : Set (AnalyticDual ρ), IsCompact U ∧
      ∀ a, (∀ m, ‖(AnalyticDual.coordinates ρ a m : ℂ)‖ = 1) → a ∈ U := by
  let : TopologicalSpace (Multiplicative M) := ⊥
  let : DiscreteTopology (Multiplicative M) := ⟨rfl⟩
  let f : PontryaginDual (Multiplicative M) → AnalyticDual ρ :=
    fun χ => (AnalyticDual.character ρ).symm (Circle.toUnits.comp χ.toMonoidHom)
  have hf : Continuous f := by
    refine continuous_induced_rng.mpr (continuous_pi fun m => ?_)
    have he : Continuous fun χ : PontryaginDual (Multiplicative M) => χ (ofAdd m) := by
      change Continuous fun χ : Multiplicative M →ₜ* Circle => χ (ofAdd m)
      exact continuous_eval_const (ofAdd m)
    have hu : Continuous Circle.toUnits :=
      Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val
    exact hu.comp he
  refine ⟨Set.range f, isCompact_range hf, ?_⟩
  intro a ha
  let χ := Langlands.Group.UnitaryCharacterExtension.toCircle (AnalyticDual.character ρ a)
    (fun m => ha m.toAdd)
  refine ⟨⟨χ, continuous_of_discreteTopology⟩, ?_⟩
  apply (AnalyticDual.character ρ).injective
  exact MonoidHom.ext fun _ => Units.ext rfl

/-- A cocycle for the trivial projection has relatively compact image exactly
when every lattice coordinate is unitary. -/
theorem bounded_iff_unitary_coordinates (z : ordinaryCocycles ρ (1 : W →ₜ* Γ)) :
    IsBoundedCochain z.val ↔ ∀ m w, ‖(scalarCharacter ρ z m w : ℂ)‖ = 1 := by
  constructor
  · rintro ⟨U, hU, hu⟩ m
    have hc : Continuous fun a => ‖(AnalyticDual.coordinates ρ a m : ℂ)‖ :=
      (Units.continuous_val.comp (continuous_coordinate ρ m)).norm
    obtain ⟨C, hC⟩ := (hU.image hc).bddAbove
    exact unitary_of_bounded (scalarCharacter ρ z m) (C := C) fun w => hC ⟨_, hu w, rfl⟩
  · intro h
    obtain ⟨U, hU, hu⟩ := compact_unitary_coordinates ρ
    exact ⟨U, hU, fun w => hu _ fun m => h m w⟩

end Coordinates

section Split

variable [TopologicalSpace Γ] {F : Type} [Field F] [TopologicalSpace F]
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsSplitTorus T.toGrp)
  (e : cocharacterLattice T ≃+ M)

/-- Evaluation of a parameter with trivial projection at rational cocharacters
transported along a given lattice identification. -/
def trivialCorrespondence :
    ordinaryCocycles ρ (1 : Fˣ →ₜ* Γ) →* (TorusPoints F T →ₜ* ℂˣ) where
  toFun z := splitCharacter T ((scalarFamily ρ z).comp e.toAddMonoidHom) hT
  map_one' := by
    apply split_character_ext T hT
    intro ν u
    rw [splitCharacter_apply]
    rfl
  map_mul' := by
    intro a b
    apply split_character_ext T hT
    intro ν u
    rw [ContinuousMonoidHom.mul_apply, splitCharacter_apply, splitCharacter_apply,
      splitCharacter_apply]
    rfl

theorem trivialCorrespondence_apply (z : ordinaryCocycles ρ (1 : Fˣ →ₜ* Γ))
    (ν : cocharacterLattice T) (u : Fˣ) :
    trivialCorrespondence ρ T hT e z (cocharacterPoint T ν u) =
      AnalyticDual.coordinates ρ (z.val u) (e ν) :=
  splitCharacter_apply T _ hT ν u

theorem trivialCorrespondence_injective :
    Function.Injective (trivialCorrespondence ρ T hT e) := by
  intro z z' heq
  apply Subtype.ext
  apply ContinuousMap.ext
  intro u
  apply (AnalyticDual.character ρ).injective
  apply MonoidHom.ext
  intro m
  obtain ⟨ν, hν⟩ := e.surjective m.toAdd
  have h := DFunLike.congr_fun heq (cocharacterPoint T ν u)
  rw [trivialCorrespondence_apply, trivialCorrespondence_apply, hν] at h
  exact h

theorem trivialCorrespondence_surjective [IsTopologicalRing F] :
    Function.Surjective (trivialCorrespondence ρ T hT e) := by
  intro χ
  let b := (restrictCharacter T χ).comp e.symm.toAddMonoidHom
  refine ⟨cocycleOfFamily ρ b, split_character_ext T hT ?_⟩
  intro ν u
  rw [trivialCorrespondence_apply, cocycleOfFamily_apply]
  change (restrictCharacter T χ (e.symm (e ν))).toMul u = _
  rw [AddEquiv.symm_apply_apply]
  rfl

theorem trivialCorrespondence_ordinary [IsTopologicalRing F] :
    IsOrdinaryTorusLLC ρ (1 : Fˣ →ₜ* Γ) (trivialCorrespondence ρ T hT e) := by
  refine ⟨trivialCorrespondence_surjective ρ T hT e, ?_, ?_⟩
  · intro z z'
    constructor
    · intro hz
      have h := trivialCorrespondence_injective ρ T hT e hz
      subst z'
      exact ⟨1, fun _ => by simp⟩
    · rintro ⟨a, ha⟩
      have h : z' = z := by
        apply Subtype.ext
        apply ContinuousMap.ext
        intro w
        rw [ha w, trivial_apply, one_smul, mul_comm a, mul_assoc,
          mul_inv_cancel, mul_one]
      rw [h]
  · intro z
    rw [bounded_iff_unitary_coordinates]
    constructor
    · intro h x
      obtain ⟨I, _, ν, p, hp⟩ := split_points_prod T hT
      rw [hp x, map_prod, Units.coe_prod, norm_prod]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [trivialCorrespondence_apply]
      exact h _ _
    · intro h m u
      obtain ⟨ν, rfl⟩ := e.surjective m
      have hu := h (cocharacterPoint T ν u)
      rw [trivialCorrespondence_apply] at hu
      exact hu

theorem trivialCorrespondence_natural {N : Type} [AddCommGroup N]
    (σ : Representation ℤ Γ N)
    (U : CommGroupScheme (Spec (CommRingCat.of F))) (hU : IsSplitTorus U.toGrp)
    (d : cocharacterLattice U ≃+ N) (f : T ⟶ U) (g : Representation.IntertwiningMap ρ σ)
    (hg : ∀ ν : cocharacterLattice T, g (e ν) = d (ν ≫ f)) :
    IsNaturalTorusLLC g (1 : Fˣ →ₜ* Γ) (trivialCorrespondence σ U hU d)
      (trivialCorrespondence ρ T hT e) (pointsHom f) := by
  intro z z' hz
  suffices h : trivialCorrespondence ρ T hT e z' =
      (trivialCorrespondence σ U hU d z).comp (pointsHom f) from DFunLike.congr_fun h
  apply split_character_ext T hT
  intro ν u
  change trivialCorrespondence ρ T hT e z' _ =
    trivialCorrespondence σ U hU d z (pointsHom f (cocharacterPoint T ν u))
  rw [← cocharacterPoint_comp, trivialCorrespondence_apply, trivialCorrespondence_apply,
    hz u, ← hg]
  rfl

end Split

end Langlands.Endoscopy.TorusLLC
