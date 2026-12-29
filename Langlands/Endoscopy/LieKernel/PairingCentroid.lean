import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof
import Langlands.Endoscopy.LieKernel.AmbientExponentialProof

/-! # Bracket invariance of invariant pairings and their intertwining operators -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry Filter Topology MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.RationalLie
open Langlands.HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.Weighted.RationalLie Langlands.Endoscopy.LieKernel.Instances

universe u

namespace Langlands.Endoscopy.LieKernel.PairingCentroid

section Character

variable {F : Type u} [Field F] [TopologicalSpace F]

/-- A linear functional killed by a nontrivial additive character on all its multiples
vanishes. -/
theorem eq_zero_of_character (ψ : UnitaryAdditiveCharacter F) {a : F}
    (h : ∀ s : F, ψ.complex (s * a) = 1) : a = 0 := by
  by_contra ha
  apply ψ.nontrivial
  ext y
  have hy := h (y / a)
  rw [div_mul_cancel₀ y ha, UnitaryAdditiveCharacter.complex_apply] at hy
  simpa using hy

/-- Two scalars with the same character values on all their multiples are equal. -/
theorem eq_of_character (ψ : UnitaryAdditiveCharacter F) {a b : F}
    (h : ∀ s : F, ψ.complex (s * a) = ψ.complex (s * b)) : a = b := by
  refine sub_eq_zero.mp (eq_zero_of_character ψ fun s => ?_)
  have h0 : ψ.complex (s * b) ≠ 0 := by
    intro h0
    have := ψ.norm_complex (s * b)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  rw [mul_sub, AddChar.map_sub_eq_div, h s, div_self h0]

end Character

section Intertwining

variable {F : Type u} [Field F] [TopologicalSpace F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

omit [TopologicalSpace F] in
/-- The form `(v, w) ↦ B(v, τ w)`. -/
def twistForm (B : Pairing G) (τ : Space G ≃ₗ[F] Space G) : LinearMap.BilinForm F (Space G) :=
  B.form.compl₂ τ.toLinearMap

omit [TopologicalSpace F] in
theorem twistForm_apply (B : Pairing G) (τ : Space G ≃ₗ[F] Space G) (v w : Space G) :
    twistForm B τ v w = B.form v (τ w) := rfl

variable {ψ ψ' : UnitaryAdditiveCharacter F} {B B' : Pairing G} {τ : Space G ≃ₗ[F] Space G}

theorem twistForm_symm (hτ : ∀ v w, ψ'.complex (B'.form v w) = ψ.complex (B.form v (τ w)))
    (v w : Space G) : twistForm B τ v w = twistForm B τ w v := by
  refine eq_of_character ψ fun s => ?_
  have e1 : s * twistForm B τ v w = B.form (s • v) (τ w) := by simp [twistForm_apply]
  have e2 : s * twistForm B τ w v = B.form w (τ (s • v)) := by simp [twistForm_apply]
  rw [e1, e2, ← hτ, ← hτ, B'.symmetric.eq]

theorem twistForm_invariant [LocallyOfFiniteType G.X.hom]
    (hτ : ∀ v w, ψ'.complex (B'.form v w) = ψ.complex (B.form v (τ w)))
    (g : rationalPoints G) (v w : Space G) :
    twistForm B τ (g • v) (g • w) = twistForm B τ v w := by
  refine eq_of_character ψ fun s => ?_
  have hg : g • (s • v) = s • (g • v) := (conjugation G g).map_smul s v
  have e1 : s * twistForm B τ (g • v) (g • w) = B.form (g • (s • v)) (τ (g • w)) := by
    simp [twistForm_apply, hg]
  have e2 : s * twistForm B τ v w = B.form (s • v) (τ w) := by simp [twistForm_apply]
  rw [e1, e2, ← hτ, ← hτ, B'.invariant]

omit [TopologicalSpace F] in
theorem twistForm_nondegenerate : (twistForm B τ).Nondegenerate := by
  refine ⟨fun v hv => B.nonsingular.1 v fun u => ?_, fun w hw => ?_⟩
  · have := hv (τ.symm u)
    rwa [twistForm_apply, LinearEquiv.apply_symm_apply] at this
  · have h0 : τ w = 0 := B.nonsingular.2 (τ w) hw
    simpa using h0

/-- The twisted form `(v, w) ↦ B(v, τ w)` is again an invariant pairing. -/
def twist [LocallyOfFiniteType G.X.hom] (hτ : ∀ v w, ψ'.complex (B'.form v w) = ψ.complex (B.form v (τ w))) : Pairing G where
  form := twistForm B τ
  symmetric := ⟨fun v w => twistForm_symm hτ v w⟩
  nonsingular := twistForm_nondegenerate
  invariant := twistForm_invariant hτ

theorem twist_form [LocallyOfFiniteType G.X.hom] (hτ : ∀ v w, ψ'.complex (B'.form v w) = ψ.complex (B.form v (τ w))) :
    (twist hτ).form = twistForm B τ := rfl

/-- The operator `τ` is self-adjoint for `B`. -/
theorem form_apply_comm (hτ : ∀ v w, ψ'.complex (B'.form v w) = ψ.complex (B.form v (τ w)))
    (v w : Space G) : B.form (τ v) w = B.form v (τ w) := by
  have := twistForm_symm hτ v w
  rw [twistForm_apply, twistForm_apply] at this
  rw [this, B.symmetric.eq]

/-- The two half phases agree after twisting. -/
theorem halfPhase_twist (hτ : ∀ v w, ψ'.complex (B'.form v w) = ψ.complex (B.form v (τ w)))
    (v : Space G) :
    ψ'.complex (B'.form v v / 2) = ψ.complex (twistForm B τ v v / 2) := by
  have h := hτ ((2 : F)⁻¹ • v) v
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  rw [div_eq_inv_mul, div_eq_inv_mul, h, twistForm_apply]

end Intertwining

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Near zero in the Lie algebra every vector has a unique exponential. -/
theorem exp_nhds (hG : IsConnectedReductive G) (dg : Ambient G) :
    ∃ U : Set (Space G), IsOpen U ∧ 0 ∈ U ∧ ∀ V ∈ U, ∃! g, IsLieExponential G V g := by
  obtain ⟨_, _, _⟩ := CartanExponentialProof.lie_top (G := G)
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  obtain ⟨a, ⟨-, U, hU, h0, hex, -⟩, -⟩ :=
    ambientExponentialExists G hG dg Measure.addHaar inferInstance
  exact ⟨U, hU, h0, hex⟩

/-- A nonzero multiple of any vector has a family of exponentials of its small multiples,
defined at `1` as well. -/
theorem exists_curve (hG : IsConnectedReductive G) (dg : Ambient G) (V : Space G) :
    ∃ c : F, c ≠ 0 ∧ ∃ h : F → rationalPoints G,
      IsLieExponential G (c • V) (h 1) ∧
      ∀ᶠ s in 𝓝 (0 : F), IsLieExponential G (s • (c • V)) (h s) := by
  obtain ⟨U, hU, h0, hex⟩ := exp_nhds hG dg
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : ContinuousSMul F (Space G) := IsModuleTopology.toContinuousSMul F _
  have hnear : ∀ W : Space G, ∀ᶠ s in 𝓝 (0 : F), s • W ∈ U := by
    intro W
    have hcont : Continuous (fun s : F => s • W) := continuous_id.smul continuous_const
    refine hcont.continuousAt.preimage_mem_nhds ?_
    rw [zero_smul]
    exact hU.mem_nhds h0
  have hτ : ∀ W : Space G, ∃ g : rationalPoints G, W ∈ U → IsLieExponential G W g := by
    intro W
    by_cases hW : W ∈ U
    · obtain ⟨g, hg, -⟩ := hex W hW
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hW⟩
  choose τ hτ using hτ
  have := LinearHaarScaling.Internal.nhdsNE_neBot (F := F)
  have hne : ∀ᶠ s in 𝓝[≠] (0 : F), s ≠ 0 := self_mem_nhdsWithin
  obtain ⟨c, hcU, hc0⟩ := (((hnear V).filter_mono nhdsWithin_le_nhds).and hne).exists
  refine ⟨c, hc0, fun s => τ (s • (c • V)), ?_, ?_⟩
  · have := hτ ((1 : F) • (c • V)) (by rwa [one_smul])
    have e : (1 : F) • (c • V) = c • V := one_smul F _
    simp only
    rw [e] at this ⊢
    exact this
  · exact (hnear (c • V)).mono fun s hs => hτ _ hs

/-- An invariant pairing satisfies `B([V, v], w) = -B(v, [V, w])`
for every `V`. -/
theorem form_skew (hG : IsConnectedReductive G) (dg : Ambient G) (B : Pairing G)
    (V v w : Space G) : B.form ⁅V, v⁆ w = -B.form v ⁅V, w⁆ := by
  obtain ⟨c, hc, h, h1, hs⟩ := exists_curve hG dg V
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have := LinearHaarScaling.Internal.nhdsNE_neBot (F := F)
  have hk := OrbitMeasuresProof.form_slope B.form (fun s y => h s • y) (fun y => ⁅c • V, y⁆)
    (fun s v w => B.invariant (h s) v w) (OrbitMeasuresProof.adjoint_slope (c • V) h h1 hs) v w
  simp only [smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul] at hk
  have h3 : c * (B.form ⁅V, v⁆ w + B.form v ⁅V, w⁆) = 0 := by linear_combination hk
  linear_combination (mul_eq_zero.mp h3).resolve_left hc

section Centroid

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ ψ' : UnitaryAdditiveCharacter F} {B B' : Pairing G} {τ : Space G ≃ₗ[F] Space G}

/-- The intertwining operator satisfies the centroid identity `τ [u, w] = [u, τ w]`. -/
theorem map_lie_right (hG : IsConnectedReductive G) (dg : Ambient G)
    (hτ : ∀ v w, ψ'.complex (B'.form v w) = ψ.complex (B.form v (τ w))) (u w : Space G) :
    τ ⁅u, w⁆ = ⁅u, τ w⁆ := by
  refine sub_eq_zero.mp (B.nonsingular.2 _ fun v => ?_)
  have h1 := form_skew hG dg (twist hτ) u v w
  have h2 := form_skew hG dg B u v (τ w)
  rw [twist_form, twistForm_apply, twistForm_apply] at h1
  rw [map_sub]
  linear_combination h1 - h2

/-- The intertwining operator also satisfies `τ [u, w] = [τ u, w]`. -/
theorem map_lie_left (hG : IsConnectedReductive G) (dg : Ambient G)
    (hτ : ∀ v w, ψ'.complex (B'.form v w) = ψ.complex (B.form v (τ w))) (u w : Space G) :
    τ ⁅u, w⁆ = ⁅τ u, w⁆ := by
  rw [← lie_skew, map_neg, map_lie_right hG dg hτ, ← lie_skew, neg_neg]

/-- The intertwining operator preserves the centralizer of every element. -/
theorem mem_cartan (hG : IsConnectedReductive G) (dg : Ambient G)
    (hτ : ∀ v w, ψ'.complex (B'.form v w) = ψ.complex (B.form v (τ w))) {x v : Space G}
    (hv : v ∈ Cartan G x) : τ v ∈ Cartan G x := by
  have hv' : ⁅x, v⁆ = 0 := hv
  show ⁅x, τ v⁆ = 0
  rw [← map_lie_right hG dg hτ, hv', map_zero]

/-- The intertwining operator carries an element to its centralizer. -/
theorem apply_mem_cartan (hG : IsConnectedReductive G) (dg : Ambient G)
    (hτ : ∀ v w, ψ'.complex (B'.form v w) = ψ.complex (B.form v (τ w))) (x : Space G) :
    τ x ∈ Cartan G x :=
  mem_cartan hG dg hτ (show ⁅x, x⁆ = 0 from lie_self x)

end Centroid

end Langlands.Endoscopy.LieKernel.PairingCentroid
