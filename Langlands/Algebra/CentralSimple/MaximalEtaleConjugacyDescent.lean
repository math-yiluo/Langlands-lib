import Langlands.Algebra.CentralSimple.MaximalEtaleGeometricComparison
import Langlands.Algebra.CentralSimple.MaximalSubfieldProductReduction
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Descent of conjugacy for maximal étale embeddings -/

noncomputable section

open scoped TensorProduct

universe u

namespace Langlands.CentralSimple

private theorem isUnit_of_injective_mulLeft {k C : Type*} [Field k] [Ring C]
    [Algebra k C] [FiniteDimensional k C] {x : C}
    (hx : Function.Injective (LinearMap.mulLeft k x)) : IsUnit x :=
  (Algebra.lmul_isUnit_iff (R := k)).mp <|
    (Module.End.isUnit_iff _).mpr ⟨hx, LinearMap.surjective_of_injective hx⟩

private theorem isUnit_of_one_tmul {k L C : Type*} [Field k] [Field L] [Algebra k L]
    [Ring C] [Algebra k C] [FiniteDimensional k C] {x : C}
    (hx : IsUnit ((1 : L) ⊗ₜ[k] x)) : IsUnit x := by
  let ι : C →ₐ[k] L ⊗[k] C := Algebra.TensorProduct.includeRight
  apply isUnit_of_injective_mulLeft (k := k)
  intro y z hyz
  apply (Algebra.TensorProduct.includeRight_injective (B := C) (algebraMap k L).injective)
  apply hx.mul_left_cancel
  change ι x * ι y = ι x * ι z
  exact (map_mul ι x y).symm.trans ((congrArg ι hyz).trans (map_mul ι x z))

private theorem exists_intertwiner_of_geometric_conjugacy
    {k L A B : Type u} [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A]
    [Algebra.Etale k A] [Ring B] [Algebra k B]
    (f g : A →ₐ[k] B) (hf : Function.Injective f) (w : (L ⊗[k] B)ˣ)
    (hw : ∀ a : A, (w : L ⊗[k] B) * ((1 : L) ⊗ₜ[k] f a) =
      ((1 : L) ⊗ₜ[k] g a) * w) :
    ∃ x : B, (∀ a : A, x * f a = g a * x) ∧
      Function.Injective ((LinearMap.mulLeft k x).comp f.toLinearMap) := by
  classical
  obtain ⟨I, _, K, _, _, chart, _⟩ := (Algebra.Etale.iff_exists_algEquiv_prod k A).mp inferInstance
  let : Fintype I := Fintype.ofFinite I
  let e (i : I) : A := chart.symm (Pi.single i 1)
  have he (i j : I) : e j * e i = if j = i then e i else 0 := by
    apply chart.injective
    rw [map_mul]
    simp only [e, chart.apply_symm_apply, ← Pi.single_mul_right]
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  let b := Module.Free.chooseBasis k L
  let ρ := TensorProduct.equivFinsuppOfBasisLeft (N := B) b
  have right (z : L ⊗[k] B) (c : B) (j : Module.Free.ChooseBasisIndex k L) :
      ρ (z * ((1 : L) ⊗ₜ[k] c)) j = ρ z j * c := by
    induction z using TensorProduct.inductionOn with
    | tmul l a =>
      simp only [ρ, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, smul_mul_assoc]
    | add y z hy hz => simp only [add_mul, map_add, Finsupp.add_apply, hy, hz]
  have left (z : L ⊗[k] B) (c : B) (j : Module.Free.ChooseBasisIndex k L) :
      ρ (((1 : L) ⊗ₜ[k] c) * z) j = c * ρ z j := by
    induction z using TensorProduct.inductionOn with
    | tmul l a =>
      simp only [ρ, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, mul_smul_comm]
    | add y z hy hz => simp only [mul_add, map_add, Finsupp.add_apply, hy, hz]
  have hproj (i : I) : ∃ j, ρ w j * f (e i) ≠ 0 := by
    by_contra! h
    have hz : ρ ((w : L ⊗[k] B) * ((1 : L) ⊗ₜ[k] f (e i))) = ρ 0 := by
      ext j
      rw [right, h j, map_zero, Finsupp.zero_apply]
    have hz' := w.isUnit.mul_left_cancel ((ρ.injective hz).trans (mul_zero _).symm)
    have ht := Algebra.TensorProduct.includeRight_injective (B := B) (algebraMap k L).injective
    have hfe : f (e i) = f 0 := by
      apply ht
      simpa only [Algebra.TensorProduct.includeRight_apply, map_zero, TensorProduct.tmul_zero] using hz'
    have hn := congrArg (fun a : A => chart a i) (hf hfe)
    simp [e] at hn
  choose j hj using hproj
  let xᵢ (i : I) : B := ρ w (j i)
  have hi (i : I) (a : A) : xᵢ i * f a = g a * xᵢ i := by
    have h := congrArg (fun z => ρ z (j i)) (hw a)
    simpa only [xᵢ, left, right] using h
  let x := ∑ i, xᵢ i * f (e i)
  refine ⟨x, ?_, LinearMap.ker_eq_bot.mp ?_⟩
  · intro a
    simp only [x, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      xᵢ i * f (e i) * f a = xᵢ i * (f a * f (e i)) := by
        rw [mul_assoc, ← map_mul, mul_comm (e i) a, map_mul]
      _ = g a * (xᵢ i * f (e i)) := by rw [← mul_assoc, hi, mul_assoc]
  · rw [LinearMap.ker_eq_bot']
    intro a ha
    change x * f a = 0 at ha
    apply chart.injective
    ext i
    rw [map_zero, Pi.zero_apply]
    by_contra h
    let c : A := chart.symm (Pi.single i ((chart a i)⁻¹))
    have hac : a * c = e i := by
      apply chart.injective
      simp only [map_mul, c, e, chart.apply_symm_apply, ← Pi.single_mul_right, mul_inv_cancel₀ h]
    have hz : x * f (e i) = 0 := by
      rw [← hac, map_mul, ← mul_assoc, ha, zero_mul]
    have hx : x * f (e i) = xᵢ i * f (e i) := by
      simp only [x, Finset.sum_mul, mul_assoc, ← map_mul, he]
      rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp)]
      simp
    exact hj i (hx.symm.trans hz)

/-- Conjugacy descends along a field extension if the first extended image
is its own centralizer and the source is finite étale. -/
theorem maximalEtaleEmbedding_conjugacy_descent
    {k L A B : Type u} [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A]
    [Algebra.Etale k A] [FiniteDimensional k A] [Ring B] [Algebra k B] [FiniteDimensional k B]
    (f g : A →ₐ[k] B) (hf : Function.Injective f)
    (h : let fL := Algebra.TensorProduct.map (AlgHom.id L L) f
         let gL := Algebra.TensorProduct.map (AlgHom.id L L) g
         (∃ w : (L ⊗[k] B)ˣ, ∀ y, gL y = w * fL y * ↑w⁻¹) ∧
           ∀ z, (∀ y, z * fL y = fL y * z) → ∃ y, fL y = z) :
    ∃ v : Bˣ, ∀ a, g a = v * f a * ↑v⁻¹ := by
  let fL := Algebra.TensorProduct.map (AlgHom.id L L) f
  let gL := Algebra.TensorProduct.map (AlgHom.id L L) g
  obtain ⟨⟨w, hw⟩, hC⟩ := h
  change ∀ y, gL y = (w : L ⊗[k] B) * fL y * ↑w⁻¹ at hw
  have hw' (y : L ⊗[k] A) : (w : L ⊗[k] B) * fL y = gL y * w := by
    rw [hw y, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨x, hx, hinj⟩ := exists_intertwiner_of_geometric_conjugacy f g hf w
    (fun a => hw' (1 ⊗ₜ[k] a))
  let xL := (1 : L) ⊗ₜ[k] x
  have hxL (y : L ⊗[k] A) : xL * fL y = gL y * xL := by
    induction y using TensorProduct.inductionOn with
    | tmul l a => simp [xL, fL, gL, Algebra.TensorProduct.tmul_mul_tmul, hx a]
    | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  have hc (y : L ⊗[k] A) : (↑w⁻¹ * xL) * fL y = fL y * (↑w⁻¹ * xL) := by
    rw [mul_assoc, hxL, hw y]
    simp only [← mul_assoc, Units.inv_mul, one_mul]
  obtain ⟨a, ha⟩ := hC _ hc
  have hxa : xL = (w : L ⊗[k] B) * fL a := by
    rw [ha, ← mul_assoc, Units.mul_inv, one_mul]
  let μ : A →ₗ[k] B := (LinearMap.mulLeft k x).comp f.toLinearMap
  have hμ (y : L ⊗[k] A) : μ.baseChange L y = xL * fL y := by
    induction y using TensorProduct.inductionOn with
    | tmul l c =>
      simp [μ, xL, fL, Algebra.TensorProduct.tmul_mul_tmul]
    | add b c hb hc => simp only [map_add, mul_add, hb, hc]
  have hμinj : Function.Injective (μ.baseChange L) :=
    Module.Flat.lTensor_preserves_injective_linearMap μ hinj
  have haunit : IsUnit a := by
    apply isUnit_of_injective_mulLeft (k := L)
    intro y z hyz
    change a * y = a * z at hyz
    apply hμinj
    simp only [hμ, hxa, mul_assoc, ← map_mul, hyz]
  obtain ⟨v, hv⟩ := isUnit_of_one_tmul (hxa ▸ w.isUnit.mul (haunit.map fL))
  refine ⟨v, fun a => ?_⟩
  calc
    g a = (g a * x) * ↑v⁻¹ := by rw [← hv, mul_assoc, Units.mul_inv, mul_one]
    _ = (x * f a) * ↑v⁻¹ := by rw [hx a]
    _ = _ := by rw [hv]

/-- Geometric maximal étale conjugacy and self-centralization give the field-center theorem. -/
theorem maximalEtaleConjugacyOverField : MaximalEtaleConjugacyOverFieldStatement.{u} := by
  intro k A B _ _ _ _ _ _ _ _ _ _ hdim f g hf hg
  exact ⟨maximalEtaleEmbedding_conjugacy_descent (L := SeparableClosure k) f g hf
    (maximalEtaleEmbedding_geometricComparison (SeparableClosure k) hdim f g hf hg),
    fun x hx => maximalEtaleEmbedding_selfCentralizer hdim f hf x hx⟩

/-- Geometric conjugacy of maximal étale embeddings descends when the extended image
is its own centralizer. -/
def MaximalEtaleConjugacyDescentStatement : Prop :=
  ∀ (k L A B : Type u) [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A]
    [Algebra.Etale k A] [FiniteDimensional k A] [Ring B] [Algebra k B] [FiniteDimensional k B]
    (f g : A →ₐ[k] B), Function.Injective f →
    (let fL := Algebra.TensorProduct.map (AlgHom.id L L) f
     let gL := Algebra.TensorProduct.map (AlgHom.id L L) g
     (∃ w : (L ⊗[k] B)ˣ, ∀ y, gL y = w * fL y * ↑w⁻¹) ∧
       ∀ z, (∀ y, z * fL y = fL y * z) → ∃ y, fL y = z) →
    ∃ v : Bˣ, ∀ a, g a = v * f a * ↑v⁻¹

theorem maximalEtaleConjugacyDescent : MaximalEtaleConjugacyDescentStatement.{u} := by
  intro k L A B _ _ _ _ _ _ _ _ _ _ f g hf h
  exact maximalEtaleEmbedding_conjugacy_descent f g hf h

end Langlands.CentralSimple
