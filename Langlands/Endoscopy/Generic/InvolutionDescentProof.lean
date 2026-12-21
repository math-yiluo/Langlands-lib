import Langlands.Endoscopy.Generic.InvolutionDescent
import Langlands.Endoscopy.Generic.IsometryChartProof
import Langlands.Endoscopy.Generic.CayleyDescentProof
import Langlands.Endoscopy.Generic.MovingModulusProof
import Langlands.Endoscopy.Generic.MovingSpectrumProof
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.LinearAlgebra.Projection

/-! # Twisted descent from an algebra anti-involution -/

noncomputable section
open MeasureTheory Topology Filter Polynomial
namespace Langlands.Endoscopy.Generic
universe g h k

namespace InvolutionDescent
variable {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F]
  {A : Type} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]

omit [ProperSpace F] [FiniteDimensional F A] in
private theorem complementary (σ : A →ₗ[F] A) (hσ : Function.Involutive σ) :
    IsCompl (LinearMap.ker (σ - LinearMap.id)) (LinearMap.ker (σ + LinearMap.id)) := by
  have ht : (2 : F) ≠ 0 := two_ne_zero
  constructor
  · rw [Submodule.disjoint_def]
    intro a ha hb
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.id_apply, sub_eq_zero] at ha hb
    rw [ha, ← two_smul F] at hb
    exact (smul_eq_zero.mp hb).resolve_left ht
  · rw [codisjoint_iff, eq_top_iff]
    intro a _
    rw [Submodule.mem_sup]
    refine ⟨(2 : F)⁻¹ • (a + σ a), ?_, (2 : F)⁻¹ • (a - σ a), ?_, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
        map_add, hσ a, sub_eq_zero, add_comm (σ a) a]
    · rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_smul,
        map_sub, hσ a, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]
    · rw [← smul_add, add_add_sub_cancel, ← two_smul F, inv_smul_smul₀ ht]

private theorem coordinates (σ : A →ₗ[F] A) (hσ : Function.Involutive σ) :
    let M := Fin (Module.finrank F (LinearMap.ker (σ - LinearMap.id))) → F
    let T := Fin (Module.finrank F (LinearMap.ker (σ + LinearMap.id))) → F
    ∃ i : (M × T) ≃L[F] A,
      (∀ a, σ a = a ↔ ∃ x, i (x,0) = a) ∧ (∀ a, σ a + a = 0 ↔ ∃ y, i (0,y) = a) := by
  let P := LinearMap.ker (σ - LinearMap.id)
  let Q := LinearMap.ker (σ + LinearMap.id)
  let p := (Module.finBasis F P).equivFun.symm
  let q := (Module.finBasis F Q).equivFun.symm
  let e := P.prodEquivOfIsCompl Q (complementary σ hσ)
  let i := ((p.prodCongr q).trans e).toContinuousLinearEquiv
  have hi x y : i (x,y) = (p x : A) + (q y : A) := rfl
  refine ⟨i, ?_, ?_⟩
  · intro a
    have h : σ a = a ↔ a ∈ P := by simp [P, sub_eq_zero]
    rw [h]
    constructor
    · intro ha
      obtain ⟨x,hx⟩ := p.surjective ⟨a,ha⟩
      exact ⟨x, by simp [hi, hx]⟩
    · rintro ⟨x,rfl⟩
      simpa only [hi, map_zero, Submodule.coe_zero, add_zero] using (p x).property
  · intro a
    have h : σ a + a = 0 ↔ a ∈ Q := by simp [Q]
    rw [h]
    constructor
    · intro ha
      obtain ⟨y,hy⟩ := q.surjective ⟨a,ha⟩
      exact ⟨y, by simp [hi, hy]⟩
    · rintro ⟨y,rfl⟩
      simpa only [hi, map_zero, Submodule.coe_zero, zero_add] using (q y).property

variable {M T : Type} [NormedAddCommGroup M] [NormedSpace F M]
  [NormedAddCommGroup T] [NormedSpace F T]

omit [CharZero F] [ProperSpace F] [FiniteDimensional F A] in
private theorem blocks (σ : A →ₗ[F] A) (hm : ∀ a b, σ (a*b) = σ b * σ a)
    (i : (M × T) ≃L[F] A) (hM : ∀ a, σ a = a ↔ ∃ x, i (x,0) = a)
    (hT : ∀ a, σ a + a = 0 ↔ ∃ y, i (0,y) = a)
    (u v : A) (hu : σ u = v) (hv : σ v = u) :
    ∃ (D : M →ₗ[F] M) (L : T →L[F] T),
      (∀ x, v * i (x,0) * u = i (D x,0)) ∧ (∀ z, v * i (0,z) * u = i (0,L z)) := by
  let c := i.symm.toContinuousLinearMap.comp (ContinuousLinearMap.mulLeftRight F A v u)
  let D := (ContinuousLinearMap.fst F M T).comp (c.comp
    (i.toContinuousLinearMap.comp (ContinuousLinearMap.inl F M T)))
  let L := (ContinuousLinearMap.snd F M T).comp (c.comp
    (i.toContinuousLinearMap.comp (ContinuousLinearMap.inr F M T)))
  refine ⟨D.toLinearMap, L, ?_, ?_⟩
  · intro x
    have hx := (hM _).mpr ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := (hM (v * i (x,0) * u)).mp (by rw [hm, hm, hu, hv, hx, mul_assoc])
    change _ = i ((i.symm (v * i (x,0) * u)).1, 0)
    rw [← hy, i.symm_apply_apply]
  · intro z
    have hz := eq_neg_of_add_eq_zero_left ((hT _).mpr ⟨z,rfl⟩)
    obtain ⟨y,hy⟩ := (hT (v * i (0,z) * u)).mp
      (by rw [hm, hm, hu, hv, hz, neg_mul, mul_neg, ← mul_assoc, neg_add_cancel])
    change _ = i (0,(i.symm (v * i (0,z) * u)).2)
    rw [← hy, i.symm_apply_apply]

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

omit [CharZero F] [ProperSpace F] [FiniteDimensional F A]
  [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
private theorem fixed_range (θ : MulAut G) (ι : H →* G) (ρ : G →* A) (σ : A →ₗ[F] A)
    (hr : IsOpenEmbedding ρ) (hf : ∀ g, θ g = g ↔ ∃ j, ι j = g)
    (ht : ∀ g, σ (ρ g) = ρ ((θ g)⁻¹)) :
    ∀ᶠ z in 𝓝 (1 : A), z ∈ Set.range (ρ.comp ι) ↔ ∀ _ : Unit, σ z * 1 * z = 1 := by
  filter_upwards [hr.isOpen_range.mem_nhds (show (1 : A) ∈ Set.range ρ from ⟨1, map_one ρ⟩)]
    with z hz
  obtain ⟨g,rfl⟩ := hz
  simp only [mul_one, ht, ← map_mul, ← map_one ρ, hr.injective.eq_iff, inv_mul_eq_one,
    forall_const]
  rw [hf]
  simp only [Set.mem_range, MonoidHom.comp_apply, hr.injective.eq_iff]

omit [CharZero F] in
private theorem twist (θ : MulAut G) (ρ : G →* A) (σ : A →ₗ[F] A)
    (hr : IsOpenEmbedding ρ) (hσ : Function.Involutive σ)
    (ht : ∀ g, σ (ρ g) = ρ ((θ g)⁻¹)) : Continuous θ ∧ Function.Involutive θ := by
  constructor
  · rw [hr.toIsEmbedding.continuous_iff]
    have h : ρ ∘ θ = σ ∘ ρ ∘ Inv.inv := by
      ext g
      simp [ht]
    rw [h]
    exact σ.continuous_of_finiteDimensional.comp (hr.continuous.comp continuous_inv)
  · intro g
    apply hr.injective
    simpa only [ht, map_inv, inv_inv] using hσ (ρ g)

end InvolutionDescent

open InvolutionDescent in
set_option maxHeartbeats 800000 in
theorem involutionDescent : InvolutionDescentStatement.{g,h,k} := by
  intro G _ _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ μ _ _ ν _ _ θ ι V
    F _ _ _ _ _ _ K _ _ _ _ A _ _ _ ρ σ hr hi hf h1 hm hσ ht hv hv' hs
  let _ := FiniteDimensional.complete F A
  let d := Module.finrank F (LinearMap.ker (σ - LinearMap.id))
  let M := Fin d → F
  let T := Fin (Module.finrank F (LinearMap.ker (σ + LinearMap.id))) → F
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace T := borel T
  let _ : BorelSpace T := ⟨rfl⟩
  obtain ⟨i,hM,hT⟩ := coordinates σ hσ
  have hrange : ∀ᶠ z in 𝓝 (1 : A), z ∈ Set.range ρ ↔ ∀ _ : Empty, σ z * 1 * z = 1 := by
    filter_upwards [hr.isOpen_range.mem_nhds (show (1 : A) ∈ Set.range ρ from ⟨1, map_one ρ⟩)]
      with z hz using ⟨fun _ j => Empty.elim j, fun _ => hz⟩
  obtain ⟨e,he0,he1,_,he⟩ := isometryChart (fun _ : Empty => (1 : A)) σ.toAddMonoidHom ρ
    i.toContinuousLinearMap i.symm.toContinuousLinearMap h1 hm hr.toIsEmbedding i.symm_apply_apply
    hrange (fun a => ⟨fun _ j => Empty.elim j, fun _ => i.surjective a⟩)
  let j := i.toContinuousLinearMap.comp (ContinuousLinearMap.inr F M T)
  let p := (ContinuousLinearMap.snd F M T).comp i.symm.toContinuousLinearMap
  have hp : Function.LeftInverse p j := fun y => congrArg Prod.snd (i.symm_apply_apply (0,y))
  have hj (a : A) : a ∈ Set.range j ↔ ∀ _ : Unit, σ a * 1 + 1 * a = 0 := by
    simp only [mul_one, one_mul, forall_const]
    exact (hT a).symm
  obtain ⟨b,hb0,hb1,_,hb⟩ := isometryChart (fun _ : Unit => (1 : A)) σ.toAddMonoidHom
    (ρ.comp ι) j p h1 hm (hr.toIsEmbedding.comp hi) hp (fixed_range θ ι ρ σ hr hf ht) hj
  let l := Algebra.leftMulMatrix (Module.finBasis F A)
  let r := (l.toMonoidHom.comp ρ).toHomUnits
  have hinj : Function.Injective r := by
    intro x y h
    exact hr.injective (Algebra.leftMulMatrix_injective (Module.finBasis F A) (congrArg Units.val h))
  let δ := (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ) ^ d
  have hδ : 0 < δ := pow_pos (NNReal.coe_pos.mpr distribHaarChar_pos) _
  obtain ⟨hθ,hinv⟩ := InvolutionDescent.twist θ ρ σ hr hσ ht
  refine cayleyDescent μ ν θ ι V δ K r e b ρ i.toContinuousLinearMap i.symm.toContinuousLinearMap
    σ.toAddMonoidHom hθ hinv hi.continuous hi.injective hf hinj hs hv hv' hδ hr.injective
    i.symm_apply_apply he0 he1 hb0 hb1 he hb h1 hm ht (fun x => (hM _).mpr ⟨x,rfl⟩) ?_
  intro m hmv
  have hu : σ (ρ (ι m)) = ρ ((ι m)⁻¹) := by rw [ht, (hf _).mpr ⟨m,rfl⟩]
  obtain ⟨D,L,hD,hL⟩ := blocks σ hm i hM hT (ρ (ι m)) (ρ ((ι m)⁻¹)) hu (hu ▸ hσ (ρ (ι m)))
  let a := i.toContinuousLinearMap.comp (ContinuousLinearMap.inl F M T)
  have ha : Function.Injective a := fun x y h => congrArg Prod.fst (i.injective h)
  have hD' (x : M) : ρ (ι m) * a (D x) = a x * ρ (ι m) := by
    change ρ (ι m) * i (D x,0) = i (x,0) * ρ (ι m)
    rw [← hD, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have hz := movingSpectrum K a.toLinearMap D (ρ (ι m)) _ ha hD'
    (Algebra.aeval_charpoly_leftMulMatrix (Module.finBasis F A) _) (hs m hmv)
  obtain ⟨C,hC,hval⟩ := movingModulus K D hz
  refine ⟨C,L,?_,hL,?_⟩
  · intro x
    rw [hC]
    exact hD x
  · rw [hval, NNReal.coe_pow, Module.finrank_pi, Fintype.card_fin]

end Langlands.Endoscopy.Generic
