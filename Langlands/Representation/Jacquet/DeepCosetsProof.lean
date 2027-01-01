import Langlands.Representation.Jacquet.DeepCosets
import Langlands.Representation.Hecke.RenardTestDecompositionProof
import Langlands.Representation.Hecke.CompactTensorFiniteCosets

/-! # Simultaneous finite expansions of a Levi test and its lifts -/

noncomputable section
namespace Langlands.Jacquet.DeepLevel
open HarmonicAnalysis MeasureTheory Hecke MulOpposite
open scoped Classical
universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [NonarchimedeanGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Type v} [Group H] [TopologicalSpace H] [T2Space H]
    [NonarchimedeanGroup H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    {ι : H →* G} {N : Subgroup G} {δ : H →* ℂ}
    {a : Subgroup.center H} {f : SchwartzBruhat H} (L : DeepLevel ι N δ a f)

private theorem eval_sum {X I : Type*} [TopologicalSpace X] (S : Finset I)
    (v : I → SchwartzBruhat X) (x : X) : (∑ i ∈ S, v i) x = ∑ i ∈ S, v i x := by
  let ev : SchwartzBruhat X →ₗ[ℂ] ℂ :=
    { toFun := fun a => a x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact map_sum ev v S

private theorem mass_one (K : OpenSubgroup H) (hc : IsCompact (K : Set H)) (h : H) :
    (∫ x, coset ν K hc h x ∂ν) = 1 := by
  let b := HeckeAlgebra.toTestFunction ν (HeckeAlgebra.normalizedIndicator ν K hc)
  change (∫ x, haarScale h * b (x * h⁻¹) ∂ν) = 1
  have hb : (∫ x, b x ∂ν) = 1 := Homomorphism.integral_normalizedIndicator ν K hc
  rw [integral_const_mul, integral_mul_right_test ν b, hb,mul_one,haarScale_mul_inverse]

omit [BorelSpace H] in
private theorem normalized_expansion (K : OpenSubgroup H) (hc : IsCompact (K : Set H))
    (hf : ∀ k : K, TestFunction.leftTranslate (k : H) f = f) :
    ∃ (S : Finset H) (r : H → ℂ), (∀ h ∈ S, f h ≠ 0) ∧
      f = ∑ h ∈ S, r h • coset ν K hc h := by
  obtain ⟨n,g,c,_,hd,hs,he⟩ := RenardTestDecomposition.leftInvariantExpansion H K hc f hf
  have mem (i : Fin n) : g i ∈ {x | ∃ k : K, x = (k : H) * g i} := ⟨1,(one_mul _).symm⟩
  have inj : Function.Injective g := by
    intro i j hij
    by_contra h
    exact Set.disjoint_left.mp (hd h) (mem i) (hij.symm ▸ mem j)
  let d := Function.extend g c 0
  let r (h : H) := d h / (haarScale h * (ν.real (K : Set H) : ℂ)⁻¹)
  refine ⟨Finset.univ.image g,r,?_,?_⟩
  · intro h hh
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
    exact (show g i ∈ Function.support (f : H → ℂ) from hs.symm ▸ Set.mem_iUnion.mpr ⟨i,mem i⟩)
  · ext x
    rw [Finset.sum_image inj.injOn, eval_sum, he]
    apply Finset.sum_congr rfl
    intro i _
    have eq : {y | ∃ k : K, y = (k : H) * g i} = {y | y * (g i)⁻¹ ∈ K} := by
      ext y
      exact ⟨fun ⟨k,hk⟩ => by rw [hk]; simp,
        fun hy => ⟨⟨_,hy⟩,(inv_mul_cancel_right _ _).symm⟩⟩
    have hd' : d (g i) = c i := inj.extend_apply _ _ _
    have hz : haarScale (g i) * (ν.real (K : Set H) : ℂ)⁻¹ ≠ 0 :=
      mul_ne_zero (left_ne_zero_of_mul_eq_one (haarScale_mul_inverse _))
        (inv_ne_zero (HeckeAlgebra.compactOpen_complex_mass_ne_zero ν K hc))
    rw [eq]
    change _ = r (g i) * (haarScale (g i) * HeckeAlgebra.normalizedIndicator ν K hc (x * (g i)⁻¹))
    rw [HeckeAlgebra.normalizedIndicator_apply,← mul_assoc (haarScale _),← mul_assoc]
    unfold r
    rw [div_mul_cancel₀ _ hz,hd']
    by_cases hx : x * (g i)⁻¹ ∈ K <;> simp [hx]

private def weight (hδ : IsLocallyConstant δ) : SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat H where
  toFun t := ⟨fun y => δ y * t y, hδ.mul t.locallyConstant, t.hasCompactSupport.mul_left⟩
  map_add' t s := by ext y; exact mul_add (δ y) (t y) (s y)
  map_smul' c t := by ext y; exact mul_left_comm (δ y) c (t y)

private def liftLinear (n : ℕ) : SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G :=
  letI := Homomorphism.rightModule μ ν ι L.continuous
  let m := (HeckeAlgebra.toTestFunction ν).symm.toLinearMap.comp
    ((weight L.smooth).comp (TestFunction.leftTranslate (a.val ^ n)).toLinearMap)
  let e := HeckeAlgebra.normalizedIndicator μ L.K L.compact
  { toFun := fun t => HeckeAlgebra.toTestFunction μ (op (m t) • e)
    map_add' := by
      intro t s
      rw [map_add, op_add, Algebra.NonUnitalModule.add_smul, map_add]
    map_smul' := by
      intro c t
      rw [map_smul m, Homomorphism.rightModule_smul_test, map_smul]
      rfl }

omit [T2Space G] [BorelSpace G] [T2Space H] [BorelSpace H]
  [μ.IsHaarMeasure] [ν.IsHaarMeasure] in
private theorem kernel (hc : IsCompact (L.preimage : Set H)) (n : ℕ) (h y : H) (x : G) :
    haarScale (ι y) * (δ y * coset ν L.preimage hc h ((a.val ^ n)⁻¹ * y)) *
      HeckeAlgebra.normalizedIndicator μ L.K L.compact (x * (ι y)⁻¹) =
    L.imageCoset μ n h x * coset ν L.preimage hc h ((a.val ^ n)⁻¹ * y) := by
  let j := (a.val ^ n)⁻¹ * y * h⁻¹
  by_cases hj : j ∈ L.preimage
  · have hK : ι j ∈ L.K := hj
    have hy : y = j * (a.val ^ n * h) := by
      have hcomm : j * a.val ^ n = a.val ^ n * j :=
        (Subgroup.mem_center_iff.mp (a ^ n).property j)
      rw [← mul_assoc, hcomm]
      simp [j, ← mul_assoc]
    have hmod : haarScale (ι j) = 1 := by
      simp [haarScale, Haar.modularCharacter_eq_one_of_mem_compactOpen L.K L.compact hK]
    have hscale : haarScale (ι y) = haarScale (ι (a.val ^ n * h)) := by
      rw [hy, map_mul ι, map_mul, hmod, one_mul]
    have hδ : δ y = δ (a.val ^ n * h) := by rw [hy, map_mul, L.trivial j hK, one_mul]
    have hi : HeckeAlgebra.normalizedIndicator μ L.K L.compact (x * (ι y)⁻¹) =
        HeckeAlgebra.normalizedIndicator μ L.K L.compact (x * (ι (a.val ^ n * h))⁻¹) := by
      rw [hy, map_mul ι, mul_inv_rev, ← mul_assoc]
      exact (HeckeAlgebra.normalizedIndicator_mem_biInvariant μ L.K L.compact).2
        ⟨(ι j)⁻¹, L.K.inv_mem hK⟩ _
    rw [hscale, hδ, hi]
    change _ = δ (a.val ^ n * h) * (haarScale (ι (a.val ^ n * h)) *
      HeckeAlgebra.normalizedIndicator μ L.K L.compact (x * (ι (a.val ^ n * h))⁻¹)) * _
    ring
  · have hz : coset ν L.preimage hc h ((a.val ^ n)⁻¹ * y) = 0 := by
      change haarScale h * HeckeAlgebra.normalizedIndicator ν L.preimage hc j = 0
      rw [HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_notMem hj, mul_zero, mul_zero]
    rw [hz, mul_zero, mul_zero, zero_mul, mul_zero]

private theorem lift_coset (hc : IsCompact (L.preimage : Set H)) (n : ℕ) (h : H)
    (hm : (∫ y, coset ν L.preimage hc h y ∂ν) = 1) :
    liftLinear μ ν L n (coset ν L.preimage hc h) = L.imageCoset μ n h := by
  ext x
  let t := coset ν L.preimage hc h
  let b := (HeckeAlgebra.toTestFunction ν).symm
    (weight L.smooth (TestFunction.leftTranslate (a.val ^ n) t))
  refine (Homomorphism.rightModule_integral μ ν ι L.continuous b
    (HeckeAlgebra.normalizedIndicator μ L.K L.compact) x).trans ?_
  calc
    _ = ∫ y, L.imageCoset μ n h x * t ((a.val ^ n)⁻¹ * y) ∂ν := by
        apply integral_congr_ae
        filter_upwards [] with y
        exact kernel μ ν L hc n h y x
    _ = _ := by
      rw [integral_const_mul, integral_mul_left_eq_self (μ := ν) (fun y => t y)]
      change _ * (∫ y, coset ν L.preimage hc h y ∂ν) = _
      rw [hm, mul_one]

theorem deepCosets : DeepCosetsStatement.{u,v} := by
  intro G _ _ _ _ _ _ _ H _ _ _ _ _ _ _ μ _ ν _ ι N δ a f L hc
  obtain ⟨S, c, hs, he⟩ := normalized_expansion ν L.preimage hc
    ((TestFunction.mem_biInvariant_iff _ _ _).mp L.invariant).1
  refine ⟨S, c, hs, he, fun n => ?_⟩
  change liftLinear μ ν L n f = _
  refine (congrArg (liftLinear μ ν L n) he).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_smul, lift_coset μ ν L hc n h (mass_one ν L.preimage hc h)]

end Langlands.Jacquet.DeepLevel
