import Langlands.Stabilization.Global.HeckeSeparation
import Langlands.Global.AdelicL2CommonLevel
import Langlands.Global.AdelicSubgroupUnimodularityProof
import Langlands.Global.FiniteAdelicGroupCompactOpenBasisProof
import Langlands.Global.InfiniteAdelicLinearRealization
import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth
import Langlands.Automorphic.GroupSchemeManifoldSmooth
import Langlands.Global.AdelicGroupPolish
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Separating the adelic identity with symmetric multipliers -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj Classical ContDiff Manifold Topology Matrix.Norms.Operator
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.Stabilization.Global
namespace HeckeData
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {D : HeckeData F G} {σ : Symmetries F G}
local notation "A" => AdelicGroupPoints F G
local notation "Ai" => InfiniteAdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G

private def Multiplier (D : HeckeData F G) (u : A → ℝ) : Prop :=
  Continuous u ∧ ∀ f ∈ D.space, (fun g => u g • f g) ∈ D.space

private theorem Multiplier.square_sub {u : A → ℝ} (h : Multiplier D u) (c : ℝ) :
    Multiplier D (fun x => (u x - c)^2) := by
  refine ⟨(h.1.sub continuous_const).pow 2, ?_⟩
  have sub (f) (hf : f ∈ D.space) : (fun x => (u x - c) • f x) ∈ D.space := by
    simpa only [sub_smul, Complex.real_smul, Pi.sub_def, Pi.smul_def, smul_eq_mul] using
      D.space.sub_mem (h.2 f hf) (D.space.smul_mem (c : ℂ) hf)
  intro f hf
  simpa only [smul_smul, pow_two] using sub _ (sub f hf)

private theorem Multiplier.add {u v : A → ℝ} (h : Multiplier D u) (k : Multiplier D v) :
    Multiplier D (fun x => u x + v x) := by
  refine ⟨h.1.add k.1, fun f hf => ?_⟩
  simpa only [add_smul, Pi.add_def] using D.space.add_mem (h.2 f hf) (k.2 f hf)

private theorem of_local_multiplier (v : Place F) (u : PlaceGroupPoints F G v → ℝ)
    (hu : Multiplier D (fun x => u (atPlace F G v x))) (hs : ∀ a, u (σ v a) = u a)
    (x : A) (hx : u (atPlace F G v x) ≠ u 1) :
    ∃ w : A → ℝ, Continuous w ∧ w x ≠ w 1 ∧
      ∀ f ∈ D.symmetric σ, (fun g => w g • f g) ∈ D.symmetric σ := by
  refine ⟨_,hu.1,by simpa only [map_one] using hx,?_⟩
  intro f hf
  refine ⟨hu.2 f hf.1, ?_⟩
  intro r a b hr ho
  dsimp only
  rw [hf.2 r a b hr ho]
  by_cases h : v = r
  · subst r; rw [hr, hs]
  · rw [ho v h]

private theorem multiplier_of_bounds (hc : D.X = ⊥) (ht : ∀ x, D.θ x = x)
    (u : A → ℝ) (hu : Continuous u)
    (hs : ∀ b : Af, (fun a => (u (pair F G a b) : ℂ)) ∈ InfinitePlotSmoothFunctions F G)
    (U : OpenSubgroup Af) (hU : ∀ k ∈ U, ∀ x : A, u (ofFinite F G k * x) = u x ∧
      u (x * ofFinite F G k) = u x)
    (P : Submodule ℂ (D.K → ℂ)) (hP : P.FG)
    (hK : ∀ x : A, (fun k : D.K => (u ((ofInfinite F G k.val)⁻¹ * x) : ℂ)) ∈ P ∧
      (fun k : D.K => (u (x * ofInfinite F G k.val) : ℂ)) ∈ P) : Multiplier D u := by
  refine ⟨hu, ?_⟩
  rintro f ⟨⟨hf,hfs,V,hV,hfV⟩,⟨C,hC,hfC⟩,_,b,hL,hR,hl,hr⟩
  have hpb : FiniteDimensional ℂ ↥(P * b.coeff) :=
    Module.Finite.iff_fg.mpr (hP.mul (Module.Finite.iff_fg.mp b.finite))
  refine ⟨⟨hu.smul hf, ?_, U.toSubgroup ⊓ V, U.isOpen.inter hV, ?_⟩,
    ⟨C,hC,?_⟩, ?_, ⟨P * b.coeff,hpb,U ⊓ b.level,inf_le_right.trans b.le⟩, ?_, ?_, ?_, ?_⟩
  · intro b' E _ _ M _ _ p hp
    simp only [functionInfiniteSlice, Complex.real_smul]
    have hm : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
    exact hm.contMDiff.comp ((hs b' E M p hp).prodMk_space (hfs b' E M p hp))
  · intro k hk x
    simp only [(hU k hk.1 x).2, hfV k hk.2 x]
  · intro x hx
    exact hfC x (fun h => hx (by simp only [h,smul_zero]))
  · intro x z
    have hz : z = 1 := Subtype.ext (show z.val ∈ (⊥ : Subgroup A) from hc ▸ z.property)
    simp [hz]
  · intro x
    simp only [Complex.real_smul]
    exact Submodule.mul_mem_mul (hK x).1 (hL x)
  · intro x
    simp only [Complex.real_smul, ht]
    exact Submodule.mul_mem_mul (hK x).2 (by simpa only [ht] using hR x)
  · intro k hk x
    simp only [(hU k hk.1 x).1, hl k hk.2 x]
  · intro k hk x
    dsimp only
    rw [hr k hk.2 x, ht, (hU k hk.1 x).2]

private theorem split_pair (a : Ai) (b : Af) : pair F G a b = ofInfinite F G a * ofFinite F G b := by
  rw [ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul]

private theorem finite_indicator (hc : D.X = ⊥) (ht : ∀ x, D.θ x = x) (p : FinitePlace F)
    (V : OpenSubgroup (PlaceGroupPoints F G (.inr p))) :
    Multiplier D (fun x => (V : Set _).indicator (fun _ => (1 : ℝ)) (atPlace F G (.inr p) x)) := by
  let a := atPlace F G (.inr p)
  let b := a.comp (ofFinite F G)
  let U := V.comap b.toMonoidHom b.continuous
  let ind := (V : Set (PlaceGroupPoints F G (.inr p))).indicator (fun _ => (1 : ℝ))
  have hi : Continuous ind := V.isClopen.continuous_indicator continuous_const
  have same {x y} (hxy : x ∈ V ↔ y ∈ V) : ind x = ind y := by
    by_cases hx : x ∈ V
    · simp [ind, hx, hxy.mp hx]
    · simp [ind, hx, mt hxy.mpr hx]
  have hai (k : Ai) : a (ofInfinite F G k) = 1 := atPlace_inr_ofInfinite F G p k
  refine multiplier_of_bounds hc ht (fun x => ind (a x)) (hi.comp a.continuous) ?_ U ?_
    _ (Submodule.fg_span_singleton (fun _ : D.K => (1 : ℂ))) ?_
  · intro y E _ _ M _ _ f _
    simp only [split_pair, map_mul, hai, one_mul]
    exact contMDiff_const
  · intro k hk x
    have h : a (ofFinite F G k) ∈ V := hk
    rw [map_mul, map_mul]
    exact ⟨same (V.mul_mem_cancel_left h), same (V.mul_mem_cancel_right h)⟩
  · intro x
    have h := Submodule.smul_mem (Submodule.span ℂ {(fun _ : D.K => (1 : ℂ))})
      (ind (a x) : ℂ) (Submodule.subset_span (Set.mem_singleton _))
    simp only [map_mul, map_inv, hai, inv_one, one_mul, mul_one, and_self]
    simpa only [Pi.smul_def, smul_eq_mul, mul_one] using h

private theorem finite_separator (red : IsConnectedReductive G) (hc : D.X = ⊥)
    (ht : ∀ x, D.θ x = x) (hσ : ∀ v, Function.Involutive (σ v))
    (p : FinitePlace F) (x : A) (hx : atPlace F G (.inr p) x ≠ 1) :
    ∃ w : A → ℝ, Continuous w ∧ w x ≠ w 1 ∧
      ∀ f ∈ D.symmetric σ, (fun g => w g • f g) ∈ D.symmetric σ := by
  let : Smooth G.X.hom := red.smooth
  let a := atPlace F G (.inr p)
  let b := (finite F G).comp (ofPlaceContinuous F G (.inr p))
  have hn : b (a x) ≠ 1 := by
    intro h
    have he := ofFinite_finite_of_atPlace_inl (g := ofPlace F G (.inr p) (a x))
      (fun w => atPlace_ofPlace_of_ne F G _ _ (by simp) _)
    change finite F G (ofPlace F G (.inr p) (a x)) = 1 at h
    rw [h,map_one] at he
    apply hx
    simpa only [map_one, atPlace_ofPlace_same] using congrArg (atPlace F G (.inr p)) he.symm
  obtain ⟨U,_,hU⟩ := (finiteAdelicGroupCompactOpenBasis F G).2.mem_iff.mp
    (isClosed_singleton.isOpen_compl.mem_nhds (show (1 : Af) ∈ {b (a x)}ᶜ from hn.symm))
  let W := U.comap b.toMonoidHom b.continuous
  let s := σ (.inr p)
  let V := W ⊓ W.comap s.toMulEquiv.toMonoidHom s.continuous
  have hnV : a x ∉ V := fun h => hU h.1 rfl
  refine of_local_multiplier (.inr p) _ (finite_indicator hc ht p V) ?_ x ?_
  · intro z
    have eq : s z ∈ V ↔ z ∈ V := by
      change s z ∈ W ∧ s (s z) ∈ W ↔ z ∈ W ∧ s z ∈ W
      rw [show s (s z) = z from hσ _ z, and_comm]
    simp only [Set.indicator, SetLike.mem_coe, show σ (.inr p) = s from rfl, eq]
  · change (V : Set _).indicator _ (a x) ≠ _
    simp [hnV]

section
variable {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B] [CompleteSpace B]

omit [CompleteSpace B] in
private theorem complex_range {J : Type} (a : B →ₗ[ℝ] (J → ℂ)) :
    ∃ P : Submodule ℂ (J → ℂ), P.FG ∧ ∀ z, a z ∈ P := by
  obtain ⟨s,hs⟩ := (show a.range.FG from Submodule.FG.of_finite)
  refine ⟨_,Submodule.fg_span (R := ℂ) s.finite_toSet,fun z => ?_⟩
  apply Submodule.span_le_restrictScalars ℝ ℂ (s : Set (J → ℂ))
  rw [hs]
  exact LinearMap.mem_range_self a z

private theorem matrix_multiplier (red : IsConnectedReductive G) (hc : D.X = ⊥)
    (ht : ∀ x, D.θ x = x) (ρ : A →* Bˣ) (hr : Continuous ρ) (hf : ∀ b, ρ (ofFinite F G b) = 1)
    (ℓ : B →L[ℝ] ℝ) : Multiplier D (fun x => ℓ (ρ x : B)) := by
  let : Smooth G.X.hom := red.smooth
  let : MeasurableSpace Ai := borel Ai
  let : BorelSpace Ai := ⟨rfl⟩
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := reductiveChartedSpace F G red
  let := reductiveLieGroup F G red
  let t (k : D.K) : B := ρ (ofInfinite F G k.val)
  let s (k : D.K) : B := ρ ((ofInfinite F G k.val)⁻¹)
  let L : B →ₗ[ℝ] (D.K → ℂ) := {
    toFun := fun z k => ℓ (s k * z)
    map_add' := by intro x y; ext1 k; simp [mul_add]
    map_smul' := by intro c x; ext1 k; simp [Complex.real_smul] }
  let R : B →ₗ[ℝ] (D.K → ℂ) := {
    toFun := fun z k => ℓ (z * t k)
    map_add' := by intro x y; ext1 k; simp [add_mul]
    map_smul' := by intro c x; ext1 k; simp [Complex.real_smul] }
  obtain ⟨P,hP,hL⟩ := complex_range L
  obtain ⟨Q,hQ,hR⟩ := complex_range R
  refine multiplier_of_bounds hc ht _ (ℓ.continuous.comp (Units.continuous_val.comp hr)) ?_
    ⊤ ?_ (P ⊔ Q) (hP.sup hQ) ?_
  · intro b
    simp only [split_pair, map_mul, hf, mul_one]
    have h := LinearLieGroup.finiteDimensionalUnitHomSmooth (smoothModel F red.smoothDimension)
      Ai B Measure.haar (ρ.comp (ofInfinite F G).toMonoidHom) (hr.comp (ofInfinite F G).continuous)
    exact (reductive_isPlotSmooth_iff_contMDiff F G red
      (fun a => (ℓ (ρ (ofInfinite F G a) : B) : ℂ))).2
      (Complex.ofRealCLM.contDiff.contMDiff.comp (ℓ.contDiff.contMDiff.comp (Units.contMDiff_val.comp h)))
  · intro k _ x
    simp only [map_mul, hf, one_mul, mul_one, and_self]
  · intro x
    simp only [map_mul, Units.val_mul]
    exact ⟨Submodule.mem_sup_left (hL (ρ x)), Submodule.mem_sup_right (hR (ρ x))⟩
end

private theorem infinite_separator (red : IsConnectedReductive G) (hc : D.X = ⊥)
    (ht : ∀ x, D.θ x = x) (hσ : ∀ v, Function.Involutive (σ v))
    (v : NumberField.InfinitePlace F) (x : A) (hx : atPlace F G (.inl v) x ≠ 1) :
    ∃ w : A → ℝ, Continuous w ∧ w x ≠ w 1 ∧
      ∀ f ∈ D.symmetric σ, (fun g => w g • f g) ∈ D.symmetric σ := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := reductiveChartedSpace F G red
  obtain ⟨N,j,hj⟩ := exists_isClosedLinearRealization F G red
  let a := atPlace F G (.inl v)
  let b := (infinite F G).comp (ofPlaceContinuous F G (.inl v))
  let ρ := j.comp b.toMonoidHom
  have hρ : Continuous ρ := hj.isClosedEmbedding.continuous.comp b.continuous
  have hn : (ρ (a x) : ArchimedeanMatrix F N) - 1 ≠ 0 := by
    intro he
    have h : b (a x) = 1 := hj.isClosedEmbedding.injective
      (show ρ (a x) = j 1 by rw [map_one]; exact Units.ext (sub_eq_zero.mp he))
    have hp := atInfinitePlace_eq_atPlace_infinite F G v (ofPlace F G (.inl v) (a x))
    change a (ofPlace F G (.inl v) (a x)) = InfiniteAdelicGroupPoints.atPlace F G v (b (a x)) at hp
    rw [h,map_one] at hp
    exact hx ((atPlace_ofPlace_same F G (.inl v) (a x)).symm.trans hp)
  obtain ⟨ℓ,_,hℓ⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr hn)
  let u (z : PlaceGroupPoints F G (.inl v)) := ℓ (ρ z : ArchimedeanMatrix F N)
  have hu : u (a x) - u 1 ≠ 0 := by
    simp only [u, map_one, Units.val_one, ← map_sub, hℓ]
    exact norm_ne_zero_iff.mpr hn
  let s := σ (.inl v)
  have h₁ : Multiplier D (fun y => u (a y)) :=
    matrix_multiplier red hc ht (ρ.comp a.toMonoidHom) (hρ.comp a.continuous)
      (by intro k; change ρ (atPlace F G (.inl v) (ofFinite F G k)) = 1
          rw [atPlace_inl_ofFinite, map_one]) ℓ
  have h₂ : Multiplier D (fun y => u (s (a y))) :=
    matrix_multiplier red hc ht (ρ.comp (s.toMulEquiv.toMonoidHom.comp a.toMonoidHom))
      (hρ.comp (s.continuous.comp a.continuous))
      (by intro k; change ρ (s (atPlace F G (.inl v) (ofFinite F G k))) = 1
          rw [atPlace_inl_ofFinite, map_one, map_one]) ℓ
  refine of_local_multiplier (.inl v) (fun z => (u z - u 1)^2 + (u (s z) - u 1)^2)
    ((h₁.square_sub (u 1)).add (h₂.square_sub (u 1))) ?_ x ?_
  · intro z
    change (u (s z) - u 1)^2 + (u (s (s z)) - u 1)^2 = _
    rw [show s (s z) = z from hσ _ z, add_comm]
  · simp only [map_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)).ne'

end HeckeData
open HeckeData

/-- A place where the point differs from the identity supplies a multiplier. -/
theorem heckeSeparation : HeckeSeparationStatement := by
  intro F _ _ G _ D σ red hc ht hσ x hx
  have hex : ∃ v, atPlace F G v x ≠ 1 := by
    by_contra! h
    exact hx (ext_atPlace F G fun v => (h v).trans (map_one _).symm)
  obtain ⟨v | p,hv⟩ := hex
  · exact infinite_separator red hc ht hσ v x hv
  · exact finite_separator red hc ht hσ p x hv

end Langlands.Stabilization.Global
