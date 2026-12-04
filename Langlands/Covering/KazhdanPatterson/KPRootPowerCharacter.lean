import Langlands.Covering.KazhdanPatterson.TorusWeylTwist
import Langlands.Covering.KazhdanPatterson.LocalPowerIndex
import Langlands.Group.GL.UpperBruhatCells
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Langlands.Representation.Jacquet.PositiveCharacter

/-! # The root characters of a Kazhdan–Patterson torus character -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons singletonLevi singletonLeviUnits)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection sectionMap)

attribute [local instance] trivialCoefficientAction

section DiagonalPower

variable {F A : Type*} [Field F] [CommGroup A] {r : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ) (n : ℕ) (hA : ∀ a : A, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

/-- The embedding of the singleton Levi maps a tuple of units to its diagonal matrix. -/
theorem leviEmbedding_singletonLevi_eq_diagonalUnits (t : Fin r → Fˣ) :
    (singletons r).leviEmbedding F (singletonLevi F t) = diagonalUnits t := by
  apply Units.ext
  rw [BlockShape.leviEmbedding_singletonLevi_val, GeneralLinear.Iwasawa.diagonalUnits_val]

include hA hσ in
private theorem cocycle_diagonal_pow_left (t u : Fin r → Fˣ) :
    σ (diagonalUnits (t ^ n), diagonalUnits u) = 1 := by
  rw [hσ, map_pow, MonoidHom.pow_apply, hA]

include hA hσ in
private theorem cocycle_diagonal_pow_right (t u : Fin r → Fˣ) :
    σ (diagonalUnits t, diagonalUnits (u ^ n)) = 1 := by
  rw [hσ, map_pow, hA]

/-- The cocycle section on diagonal `n`-th powers is a homomorphism to the centre of
    the actual covered torus. It sends `t` to the section at `diag(t)^n`. -/
def kpTorusPowerSection : (Fin r → Fˣ) →* Subgroup.center (leviPreimage (singletons r) σ) where
  toFun t := by
    refine ⟨⟨sectionMap σ (diagonalUnits (t ^ n)),
      ⟨singletonLevi F (t ^ n), leviEmbedding_singletonLevi_eq_diagonalUnits (t ^ n)⟩⟩, ?_⟩
    rw [Subgroup.mem_center_iff]
    intro x
    obtain ⟨m, hm⟩ := x.property
    let u := singletonLeviUnits F m
    have hx : diagonalUnits u = (x : σ.Extension).right := by
      rw [← leviEmbedding_singletonLevi_eq_diagonalUnits, BlockShape.singletonLevi_singletonLeviUnits]
      exact hm
    apply Subtype.ext
    apply NormalizedTwoCocycle.Extension.ext
    · simp only [Subgroup.coe_mul, NormalizedTwoCocycle.Extension.mul_left,
        NormalizedTwoCocycle.Extension.sectionMap_left,
        NormalizedTwoCocycle.Extension.sectionMap_right, smul_one,
        ← hx, cocycle_diagonal_pow_left σ H c n hA hσ,
        cocycle_diagonal_pow_right σ H c n hA hσ, mul_one, one_mul]
      rfl
    · simp only [Subgroup.coe_mul, NormalizedTwoCocycle.Extension.mul_right,
        NormalizedTwoCocycle.Extension.sectionMap_right, ← hx, ← map_mul, mul_comm]
  map_one' := by
    apply Subtype.ext (Subtype.ext ?_)
    change sectionMap σ (diagonalUnits ((1 : Fin r → Fˣ) ^ n)) = 1
    rw [one_pow, map_one]
    rfl
  map_mul' t u := by
    apply Subtype.ext (Subtype.ext ?_)
    change sectionMap σ (diagonalUnits ((t * u) ^ n)) =
      sectionMap σ (diagonalUnits (t ^ n)) * sectionMap σ (diagonalUnits (u ^ n))
    rw [mul_pow, map_mul, NormalizedTwoCocycle.Extension.sectionMap_mul,
      cocycle_diagonal_pow_left σ H c n hA hσ, map_one, one_mul]

@[simp]
theorem kpTorusPowerSection_apply_coe (t : Fin r → Fˣ) :
    (((kpTorusPowerSection σ H c n hA hσ t).val : leviPreimage (singletons r) σ) : σ.Extension) =
      sectionMap σ (diagonalUnits (t ^ n)) := rfl

include hA hσ in
private theorem pow_eq_torusPowerSection {x : σ.Extension} (a : Fin r → Fˣ)
    (hx : x.right = diagonalUnits (a ^ n)) :
    x ^ n = sectionMap σ (diagonalUnits ((a ^ n) ^ n)) := by
  have hr (k : ℕ) : (x ^ k).right = diagonalUnits ((a ^ n) ^ k) := by
    change projection σ (x ^ k) = _
    rw [map_pow, show projection σ x = _ from hx, ← map_pow]
  have hl (k : ℕ) : (x ^ k).left = x.left ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ x, NormalizedTwoCocycle.Extension.mul_left, ih, hr, hx,
        cocycle_diagonal_pow_right σ H c n hA hσ, mul_one, pow_succ]
      rfl
  exact NormalizedTwoCocycle.Extension.ext ((hl n).trans (hA x.left)) (hr n)

/-- The diagonal cocharacter for the root in positions `i` and `j`. Its entries in
    the two distinct positions are `x` and `x⁻¹`, respectively. -/
def kpRootDiagonal (i j : Fin r) : Fˣ →* (Fin r → Fˣ) :=
  MonoidHom.mulSingle (fun _ : Fin r => Fˣ) i * (MonoidHom.mulSingle (fun _ : Fin r => Fˣ) j)⁻¹

theorem kpRootDiagonal_apply {i j : Fin r} (hij : i ≠ j) (x : Fˣ) (k : Fin r) :
    kpRootDiagonal i j x k = if k = i then x else if k = j then x⁻¹ else 1 := by
  by_cases hi : k = i
  · subst k
    simp [kpRootDiagonal, hij]
  · by_cases hj : k = j
    · subst k
      simp [kpRootDiagonal, hi]
    · simp [kpRootDiagonal, hi, hj]

/-- The character `ω_α^n` for `α = (i,j)` in Kazhdan–Patterson, I.2, obtained from
    `ω` on the centre by the section on the `n`-th power of the diagonal coroot. -/
def kpRootPowerCharacter (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ)
    (i j : Fin r) : Fˣ →* ℂˣ :=
  ω.comp ((kpTorusPowerSection σ H c n hA hσ).comp (kpRootDiagonal i j))

end DiagonalPower

section LocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

/-- The torus power section is continuous in the open-splitting topology. -/
theorem continuous_kpTorusPowerSection (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) :
    letI := D.topology
    Continuous (kpTorusPowerSection σ H c n hA hσ) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let U := localFieldUnitPowers n hn
  let S : Set (Fin r → Fˣ) := {t | diagonalUnits t ∈ D.base ∧ ∀ i, t i ∈ U}
  have hdiag : Continuous (diagonalUnits (m := r) (F := F)) :=
    GeneralLinear.continuous_diagonalUnits r
  have hS : IsOpen S := by
    have heq : S = (diagonalUnits ⁻¹' (D.base : Set (GeneralLinear r F))) ∩
        ⋂ i : Fin r, (fun t : Fin r → Fˣ => t i) ⁻¹' (U : Set Fˣ) := by
      ext t
      simp [S]
    rw [heq]
    exact (D.base.isOpen.preimage hdiag).inter
      (isOpen_iInter_of_finite fun i => U.isOpen.preimage (continuous_apply i))
  have h1 : (1 : Fin r → Fˣ) ∈ S := by simp [S]
  let lift (t : S) : σ.Extension := D.lift ⟨diagonalUnits t.val, t.property.1⟩
  have hLift : Continuous lift :=
    D.isOpenEmbedding_lift.continuous.comp ((hdiag.comp continuous_subtype_val).subtype_mk _)
  let f (t : Fin r → Fˣ) : σ.Extension :=
    ((kpTorusPowerSection σ H c n hA hσ t).val : σ.Extension)
  have hf : ContinuousOn (kpTorusPowerSection σ H c n hA hσ) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : S.domRestrict f = (fun t : S => lift t ^ n) := by
      funext t
      have hpow (i : Fin r) : ∃ a : Fˣ, a ^ n = t.val i := t.property.2 i
      choose a ha using hpow
      have hta : a ^ n = t.val := funext ha
      have hx : (lift t).right = diagonalUnits t.val := D.projects _
      change sectionMap σ (diagonalUnits (t.val ^ n)) = lift t ^ n
      rw [← hta] at hx ⊢
      exact (pow_eq_torusPowerSection σ H c n hA hσ a hx).symm
    have hc : Continuous (S.domRestrict f) := heq ▸ hLift.pow n
    exact (hc.subtype_mk _).subtype_mk _
  apply continuous_of_continuousAt_one (kpTorusPowerSection σ H c n hA hσ)
  exact hf.continuousAt (hS.mem_nhds h1)

private theorem continuous_kpRootDiagonal (i j : Fin r) :
    Continuous (kpRootDiagonal (F := F) i j) := by
  classical
  have h (k : Fin r) : Continuous (MonoidHom.mulSingle (fun _ : Fin r => Fˣ) k) := by
    apply continuous_pi
    intro l
    by_cases hkl : l = k
    · subst l
      simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
      exact continuous_id
    · simpa only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hkl] using
        (continuous_const : Continuous fun _ : Fˣ => (1 : Fˣ))
  exact (h i).mul (h j).inv

/-- A continuous torus central character gives a continuous character of the field units. -/
theorem continuous_kpRootPowerCharacter (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ)
    (hω : letI := D.topology; Continuous ω) (i j : Fin r) :
    Continuous (kpRootPowerCharacter σ H c n hA hσ ω i j) := by
  let : TopologicalSpace σ.Extension := D.topology
  exact hω.comp ((continuous_kpTorusPowerSection σ H c hA hσ D hn).comp
    (continuous_kpRootDiagonal i j))

/-- The positive residue-normalized absolute value of a field unit, as a complex
    character. -/
noncomputable abbrev kpAbsoluteValueCharacter (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : Fˣ →* ℂˣ :=
  Jacquet.complexCharacter (Plancherel.fieldNormUnits F)

theorem kpAbsoluteValueCharacter_apply (x : Fˣ) :
    (kpAbsoluteValueCharacter F x : ℂ) = (LocalField.residueNormalizedAbsoluteValue F x : ℂ) :=
  rfl

/-- The exceptional condition of Kazhdan–Patterson, I.2, on a torus central character.
    The root character equals the absolute value at each positive simple root. -/
def IsKPExceptionalCharacter (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ) : Prop :=
  ∀ i j : Fin r, i.val + 1 = j.val →
    kpRootPowerCharacter σ H c n hA hσ ω i j = kpAbsoluteValueCharacter F

end LocalField

end Langlands.KazhdanPatterson
