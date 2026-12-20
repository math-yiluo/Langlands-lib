import Langlands.Endoscopy.Generic.IsometryModulus
import Langlands.Endoscopy.Generic.IsometryChartProof
import Langlands.Endoscopy.Generic.RadicalModulusProof
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Compatible Cayley charts on the group and the stabilizer -/

noncomputable section
open Filter Topology MulAction
namespace Langlands.Endoscopy.Generic
universe g

variable {F : Type} [NontriviallyNormedField F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {V : Type} [NormedAddCommGroup V] [NormedSpace F V] [IsUltrametricDist V]
  [FiniteDimensional F V]
  {A : Type} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
  {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G]

private theorem volume_chart {ι : Type} (b : ι → A) (σ : A →+ A) (ρ : G →* A) (i : V →ₗ[F] A)
    (h1 : σ 1 = 1) (hm : ∀ a c, σ (a * c) = σ c * σ a)
    (hr : IsEmbedding ρ) (hj : Function.Injective i)
    (hρ : ∀ᶠ z in 𝓝 (1 : A), z ∈ Set.range ρ ↔ ∀ j, σ z * b j * z = b j)
    (hi : ∀ v, v ∈ Set.range i ↔ ∀ j, σ v * b j + b j * v = 0) :
    ∃ e : V → G, LocalHaarChart e ∧
      ∀ᶠ y in 𝓝 (0 : V), ρ (e y) * (1 - i y) = 1 + i y ∧ IsUnit (1 - i y) := by
  let : ProperSpace V := FiniteDimensional.proper F V
  let : ProperSpace A := FiniteDimensional.proper F A
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  obtain ⟨e, _, _, he, hc⟩ := isometryChart b σ ρ i.toContinuousLinearMap p.toContinuousLinearMap
    h1 hm hr (fun y => DFunLike.congr_fun hp y) hρ hi
  refine ⟨e, he, hc.and ?_⟩
  exact (continuous_const.sub i.continuous_of_finiteDimensional).continuousAt.preimage_mem_nhds
    (Units.isOpen.mem_nhds (show IsUnit (1 - i 0) by simp))

private theorem second_form {b z X a : A} (hb : IsUnit b) (hz : IsUnit z) (h : a * b * z = b) :
    a * (b * X) * z = b * X ↔ z * X = X * z := by
  have hu : IsUnit (a * b) := (Units.isUnit_mul_units _ hz.unit).mp (show IsUnit (a * b * z) by rwa [h])
  calc
    a * (b * X) * z = b * X ↔ (a * b) * (X * z) = (a * b) * (z * X) := by
      rw [← mul_assoc (a * b) z, h]
      simp only [mul_assoc]
    _ ↔ z * X = X * z := hu.mul_right_inj.trans eq_comm

private theorem second_skew {b y X a : A} (hb : IsUnit b) (h : a * b + b * y = 0) :
    a * (b * X) + b * X * y = 0 ↔ y * X = X * y := by
  rw [← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul, neg_add_eq_zero, mul_assoc, mul_assoc,
    hb.mul_right_inj]

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] in
private theorem cayley_conj (ρ : G →* A) (hr : Function.Injective ρ) (u v w : G) (X Y : A)
    (ha : Y * ρ u = ρ u * X) (hX : ρ v * (1 - X) = 1 + X)
    (hY : ρ w * (1 - Y) = 1 + Y) (h : IsUnit (1 - Y)) : w = u * v * u⁻¹ := by
  apply hr
  apply h.mul_left_inj.mp
  apply ((Group.isUnit u).map ρ).mul_left_inj.mp
  have hsub : (1 - Y) * ρ u = ρ u * (1 - X) := by rw [sub_mul, one_mul, ha, mul_sub, mul_one]
  rw [hY, mul_assoc (ρ _) (1 - Y), hsub, ← mul_assoc, ← map_mul, inv_mul_cancel_right,
    map_mul, mul_assoc, hX, add_mul, one_mul, ha, mul_add, mul_one]

/-- Use the forms `b` and `b * i x` to identify the stabilizer chart. -/
theorem isometryModulus : IsometryModulusStatement := by
  intro F _ _ _ _ V _ _ _ _ A _ _ _ G _ _ _ _ _ _ _ _ _ _ b σ ρ i ω x hb h1 hm hr hj hρ hi ha
    halt hinv hk hu
  let : ProperSpace F := .of_locallyCompactSpace F
  let : IsModuleTopology F V := isModuleTopologyOfFiniteDimensional
  obtain ⟨e,he,hc⟩ := volume_chart (fun _ : Unit => b) σ ρ i h1 hm hr hj
    (by simpa using hρ) (by simpa using hi)
  let S := stabilizer G x
  let K := LinearMap.ker (ω x)
  let ρ' := ρ.comp S.subtype
  let i' := i.comp K.subtype
  let B := fun j : Bool => if j then b * i x else b
  have hr' : IsEmbedding ρ' := hr.comp IsEmbedding.subtypeVal
  have hj' : Function.Injective i' := hj.comp Subtype.val_injective
  have hcomm (g : G) : g ∈ S ↔ ρ g * i x = i x * ρ g := by
    rw [← ha, ((Group.isUnit g).map ρ).mul_left_inj, hj.eq_iff]
    rfl
  have hρ' : ∀ᶠ z in 𝓝 (1 : A), z ∈ Set.range ρ' ↔ ∀ j, σ z * B j * z = B j := by
    filter_upwards [hρ] with z hz
    simp only [Bool.forall_bool, B, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨⟨g,hg⟩, rfl⟩
      change σ (ρ g) * b * ρ g = b ∧ σ (ρ g) * (b * i x) * ρ g = b * i x
      have heq : σ (ρ g) * b * ρ g = b := hz.mp ⟨g,rfl⟩
      exact ⟨heq, (second_form hb ((Group.isUnit g).map ρ) heq).mpr ((hcomm g).mp hg)⟩
    · rintro ⟨h,h'⟩
      obtain ⟨g,rfl⟩ := hz.mpr h
      have hg := (hcomm g).mpr ((second_form hb ((Group.isUnit g).map ρ) h).mp h')
      exact ⟨⟨g,hg⟩,rfl⟩
  have hi' : ∀ v, v ∈ Set.range i' ↔ ∀ j, σ v * B j + B j * v = 0 := by
    intro v
    simp only [Bool.forall_bool, B, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨⟨y,hy⟩, rfl⟩
      have heq := (hi (i y)).mp ⟨y,rfl⟩
      exact ⟨heq, (second_skew hb heq).mpr ((hk y).mp hy)⟩
    · rintro ⟨h,h'⟩
      obtain ⟨y,rfl⟩ := (hi v).mpr h
      exact ⟨⟨y,(hk y).mpr ((second_skew hb h).mp h')⟩,rfl⟩
  have hs : IsEmbedding (S.subtype : S → G) := IsEmbedding.subtypeVal
  let : SecondCountableTopology S := hs.secondCountableTopology
  obtain ⟨d,hd,hdc⟩ := volume_chart B σ ρ' i' h1 hm hr' hj' hρ' hi'
  apply radicalModulus ω x e d halt hinv he hd
  · have ht : Tendsto K.subtype (𝓝 0) (𝓝 0) := by
      simpa using K.subtype.continuous_of_finiteDimensional.continuousAt (x := 0) |>.tendsto
    filter_upwards [hdc, ht.eventually hc] with y hy hy'
    apply hr.injective
    exact hy'.2.mul_left_inj.mp (hy.1.trans hy'.1.symm)
  · intro t
    obtain ⟨u,hx⟩ := hu t
    refine ⟨u,hx,?_⟩
    let T := (DistribMulAction.toLinearEquiv F V u).toLinearMap
    have ht : Tendsto T (𝓝 0) (𝓝 0) := by
      simpa using T.continuous_of_finiteDimensional.continuousAt (x := 0) |>.tendsto
    filter_upwards [hc,ht.eventually hc] with y hy hy'
    exact cayley_conj ρ hr.injective u (e y) (e (u • y)) (i y) (i (u • y))
      (ha u y) hy.1 hy'.1 hy'.2

end Langlands.Endoscopy.Generic
