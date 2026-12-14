import Langlands.Representation.RealReductive.CompactCartanAntiDual
import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.ZuckermanCoefficientActions

/-! # Hermitian pairings on representative functions -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair MeasureTheory RealReductiveGroup
open scoped TensorProduct ComplexConjugate

attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "K" => R.maximalCompact
local notation "L" => R.complexLieAlgebra
local notation "𝔨" => R.kAlgebra

variable {R} {V : Type w} [AddCommGroup V] [Module ℂ V]
  (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)

theorem continuous_pair (f g : functions R V) : Continuous fun k => B (f.val k) (g.val k) := by
  obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
  obtain ⟨F, _, r, y, rfl⟩ := exists_coeff g
  let b := Module.finBasis ℂ E.Space
  let c := Module.finBasis ℂ F.Space
  have he (k : K) : B (p (E.groupAction k x)) (r (F.groupAction k y)) =
      ∑ i, ∑ j, b.coord i (E.groupAction k x) *
        (conj (c.coord j (F.groupAction k y)) * B (p (b i)) (r (c j))) := by
    conv_lhs => rw [← b.sum_repr (E.groupAction k x), ← c.sum_repr (F.groupAction k y)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_smulₛₗ,
      smul_eq_mul, Module.Basis.coord_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [coeff_apply, he]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (E.isGKModule.2.1 x (b.coord i)).mul
      ((continuous_star.comp (F.isGKModule.2.1 y (c.coord j))).mul continuous_const)

theorem integrable_pair (f g : functions R V) :
    Integrable (fun k => B (f.val k) (g.val k)) R.maximalCompactHaar :=
  (continuous_pair B f g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable (R) in
/-- The pairing obtained by integrating the pointwise pairing over the compact group. -/
def haarForm : functions R V →ₗ[ℂ] functions R V →ₗ⋆[ℂ] ℂ where
  toFun f := {
    toFun g := ∫ k, B (f.val k) (g.val k) ∂R.maximalCompactHaar
    map_add' g h := by
      simp only [Submodule.coe_add, Pi.add_apply, map_add]
      exact integral_add (integrable_pair B f g) (integrable_pair B f h)
    map_smul' c g := by
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, map_smulₛₗ, integral_smul] }
  map_add' f g := by
    apply LinearMap.ext
    intro h
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
      Pi.add_apply, map_add]
    exact integral_add (integrable_pair B f h) (integrable_pair B g h)
  map_smul' c f := by
    apply LinearMap.ext
    intro g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      Submodule.coe_smul_of_tower, Pi.smul_apply, map_smul, integral_smul]

theorem haarForm_apply (f g : functions R V) :
    haarForm R B f g = ∫ k, B (f.val k) (g.val k) ∂R.maximalCompactHaar := rfl

theorem haarForm_conj (hB : ∀ x y, conj (B x y) = B y x) (f g : functions R V) :
    conj (haarForm R B f g) = haarForm R B g f := by
  simp only [haarForm_apply, ← integral_conj, hB]

theorem haarForm_rightAction (k : K) (f g : functions R V) :
    haarForm R B (rightAction R V k f) (rightAction R V k g) = haarForm R B f g :=
  integral_mul_right_eq_self (μ := R.maximalCompactHaar) (fun l => B (f.val l) (g.val l)) k

variable {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}

theorem haarForm_twisted (hB : R.IsInvariantHermitian d B) :
    R.IsInvariantHermitian (twisted d) (haarForm R B) := by
  refine ⟨haarForm_conj B hB.1, fun X f g => ?_⟩
  have he (k : K) : R.complexLieConj (R.pairAdjoint k X) = R.pairAdjoint k (R.complexLieConj X) := by
    induction X using TensorProduct.inductionOn with
    | tmul z Y => rfl
    | add Y Z hY hZ => rw [map_add, map_add, hY, hZ, map_add, map_add]
  simp only [haarForm_apply, twisted_apply, hB.2, he, integral_neg]

/-- Left translation, using the inverse of the translating element. -/
def leftTranslate (k : K) : Module.End ℂ (functions R V) where
  toFun f := ⟨fun l => f.val (k⁻¹ * l), by
    obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
    exact ⟨E, inferInstance, p.comp (E.groupAction k⁻¹), x, fun l => by simp⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem haarForm_leftTranslate (k : K) (f g : functions R V) :
    haarForm R B (leftTranslate k f) g = haarForm R B f (leftTranslate k⁻¹ g) := by
  have h := integral_mul_left_eq_self (μ := R.maximalCompactHaar)
    (fun l => B (f.val (k⁻¹ * l)) (g.val l)) k
  simp only [inv_mul_cancel_left] at h
  rw [haarForm_apply, haarForm_apply]
  change _ = ∫ l, B (f.val l) (g.val (k⁻¹⁻¹ * l)) ∂R.maximalCompactHaar
  rw [inv_inv]
  exact h.symm

private theorem hasDerivAt_end (E : ModuleRep.{v,u,u} R.compactPair) [FiniteDimensional ℂ E.Space]
    (γ : ℝ → K) (X : 𝔨) (hX : R.IsPairTangent γ X)
    (F : Module.Dual ℂ (Module.End ℂ E.Space)) :
    HasDerivAt (fun t => F (E.groupAction (γ t))) (F (E.lieAction X)) 0 := by
  let b := Module.finBasis ℂ E.Space
  let p (i : Fin (Module.finrank ℂ E.Space)) : E.Space →ₗ[ℂ] Module.End ℂ E.Space :=
    LinearMap.smulRightₗ (b.coord i)
  have he (T : Module.End ℂ E.Space) : F T = ∑ i, F (p i (T (b i))) := by
    rw [← map_sum]
    apply congrArg F
    apply LinearMap.ext
    intro x
    conv_lhs => rw [← b.sum_repr x, map_sum]
    simp only [LinearMap.sum_apply, p, LinearMap.smulRightₗ_apply, LinearMap.smulRight_apply,
      Module.Basis.coord_apply, map_smul]
  rw [he (E.lieAction X)]
  conv => arg 1; ext t; rw [he]
  exact HasDerivAt.fun_sum fun i _ => E.isGKModule.2.2.1 γ X hX (b i) (F.comp (p i))

theorem hasDerivAt_leftTranslate (γ : ℝ → K) (X : 𝔨) (hX : R.IsPairTangent γ X)
    (f : functions R V) (ℓ : Module.Dual ℂ (functions R V)) :
    HasDerivAt (fun t => ℓ (leftTranslate (γ t) f)) (ℓ (leftLie R V X f)) 0 := by
  obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
  let F : Module.End ℂ E.Space →ₗ[ℂ] functions R V := {
    toFun T := coeff E (p.comp T) x
    map_add' T U := functions_ext fun l => by simp
    map_smul' c T := functions_ext fun l => by simp }
  have he (k : K) : leftTranslate k (coeff E p x) = F (E.groupAction k⁻¹) := by
    apply functions_ext
    intro l
    change p (E.groupAction (k⁻¹ * l) x) = _
    rw [map_mul]
    rfl
  simp only [he, leftLie_coeff]
  exact hasDerivAt_end E _ (-X) (R.isPairTangent_inv hX) (ℓ.comp F)

theorem haarForm_leftLie (hB : ∀ x y, conj (B x y) = B y x)
    (γ : ℝ → K) (X : 𝔨) (hX : R.IsPairTangent γ X) (f g : functions R V) :
    haarForm R B (leftLie R V X f) g = -haarForm R B f (leftLie R V X g) := by
  have h₁ := hasDerivAt_leftTranslate γ X hX f ((haarForm R B).flip g)
  have h₂ := hasDerivAt_leftTranslate _ (-X) (R.isPairTangent_inv hX) g ((haarForm R B).flip f)
  have h₃ := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 h₂
  simp only [LinearMap.flip_apply, haarForm_leftTranslate] at h₁
  simp only [Function.comp_def, Complex.conjCLE_apply, LinearMap.flip_apply, haarForm_conj B hB,
    map_neg, LinearMap.neg_apply] at h₃
  exact (h₁.unique h₃).trans (congrArg Neg.neg (haarForm_conj B hB _ _))

private theorem conj_tangent {γ : ℝ → K} {X : 𝔨} (h : R.IsPairTangent γ X) :
    R.complexLieConj X = X.val := by
  obtain ⟨_, Y, he, _⟩ := h
  rw [he, complexLieConj_tmul, map_one]

variable (R) in
/-- Conjugation of the complexified compact Lie algebra relative to its real form. -/
def compactConj : 𝔨 →ₗ⋆[ℂ] 𝔨 where
  toFun X := ⟨R.complexLieConj X, by
    let S : Submodule ℂ 𝔨 := {
      carrier := {Y | R.complexLieConj Y ∈ R.kAlgebra}
      zero_mem' := by simp
      add_mem' := by
        intro Y Z hY hZ
        change R.complexLieConj ((Y : L) + Z) ∈ R.kAlgebra
        rw [map_add]
        exact R.kAlgebra.add_mem hY hZ
      smul_mem' := by
        intro c Y hY
        change R.complexLieConj (c • (Y : L)) ∈ R.kAlgebra
        rw [complexLieConj_smul]
        exact R.kAlgebra.smul_mem _ hY }
    apply mem_of_forall_isPairTangent (R := R) (S := S) _ X
    intro γ Y hY
    change R.complexLieConj Y ∈ R.kAlgebra
    rw [conj_tangent hY]
    exact Y.property⟩
  map_add' X Y := Subtype.ext (map_add _ _ _)
  map_smul' c X := Subtype.ext (complexLieConj_smul (R := R) c X.val)

@[simp] theorem compactConj_involutive (X : 𝔨) : compactConj R (compactConj R X) = X :=
  Subtype.ext (complexLieConj_complexLieConj X.val)

theorem compactConj_bracket (X Y : 𝔨) :
    compactConj R ⁅X, Y⁆ = ⁅compactConj R X, compactConj R Y⁆ :=
  Subtype.ext (R.complexLieConj_bracket X Y)

theorem haarForm_diagonal (hB : R.IsInvariantHermitian d B) (X : 𝔨) (f g : functions R V) :
    haarForm R B (diagonal d X f) g = -haarForm R B f (diagonal d (compactConj R X) g) := by
  let S : Submodule ℂ 𝔨 := {
    carrier := {Y | haarForm R B (diagonal d Y f) g = -haarForm R B f (diagonal d (compactConj R Y) g)}
    zero_mem' := by simp
    add_mem' := by
      intro Y Z hY hZ
      simp only [Set.mem_ofPred_eq, map_add, LinearMap.add_apply] at hY hZ ⊢
      rw [hY, hZ, neg_add]
    smul_mem' := by
      intro c Y hY
      simp only [Set.mem_ofPred_eq, map_smul, map_smulₛₗ, LinearMap.smul_apply, Complex.conj_conj] at hY ⊢
      rw [hY, smul_neg] }
  apply mem_of_forall_isPairTangent (R := R) (S := S) _ X
  intro γ Y hY
  have hy : compactConj R Y = Y := Subtype.ext (conj_tangent hY)
  have hpt : haarForm R B (pointwise R (d Y) f) g = -haarForm R B f (pointwise R (d Y) g) := by
    simp only [haarForm_apply, pointwise_apply, hB.2, conj_tangent hY, integral_neg]
  change haarForm R B (diagonal d Y f) g = -haarForm R B f (diagonal d (compactConj R Y) g)
  rw [hy]
  change haarForm R B (leftLie R V Y f + pointwise R (d Y) f) g =
    -haarForm R B f (leftLie R V Y g + pointwise R (d Y) g)
  rw [map_add, LinearMap.add_apply, map_add, haarForm_leftLie B hB.1 γ Y hY, hpt, neg_add]

end Langlands.RealReductive.Zuckerman
