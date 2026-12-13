import Langlands.Shimura.Unitary.HarrisClozelRegularNormRealizationStatement
import Langlands.Shimura.Unitary.HarrisClozelPowerBasisHermitian
import Langlands.Shimura.Unitary.HarrisClozelNonsplitPlaceMatching
import Langlands.LinearAlgebra.MonogenicEmbeddingConjugacy
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.Algebra.BrauerCorestriction.GaloisDescent

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix TensorProduct
namespace Langlands.Shimura.ClozelPadicPlace
open AlgebraInvolution hiding map_one map_mul
open Langlands.GaloisDescent Langlands.GroupScheme.SU3Root
  Langlands.BaseChange Langlands.JacquetLanglands

variable {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E]
  [FiniteDimensional k E] [Algebra.IsQuadraticExtension k E]
  (c : E ≃ₐ[k] E) (hc : ∀ x, c (c x) = x) (hne : c ≠ 1)

private theorem existsPowerBasis (A : Type) [CommRing A] [Algebra k A] [FiniteDimensional k A]
    [IsReduced A] : Nonempty (PowerBasis k A) := by
  classical
  let : IsArtinianRing A := IsArtinianRing.of_finite k A
  let K (i : MaximalSpectrum A) := A ⧸ i.asIdeal
  let (i : MaximalSpectrum A) : Field (K i) := Ideal.Quotient.field i.asIdeal
  let (i : MaximalSpectrum A) : Module.Finite k (K i) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom k A (K i)).toLinearMap
      Ideal.Quotient.mk_surjective
  let := Fintype.ofFinite (MaximalSpectrum A)
  let e : A ≃ₐ[k] (∀ i, K i) := (IsArtinianRing.equivPi A).restrictScalars k
  obtain ⟨x, hx⟩ := exists_adjoin_pi_eq_top (F := k) K
  have hy : Algebra.adjoin k {e.symm x} = ⊤ := by
    change Algebra.adjoin k {e.symm.toAlgHom x} = ⊤
    rw [← Set.image_singleton, Algebra.adjoin_image, hx, Algebra.map_top,
      (AlgHom.range_eq_top _).mpr e.symm.surjective]
  exact ⟨PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral _) hy⟩

variable {A : Type} [CommRing A] [Algebra E A] [Algebra k A] [IsScalarTower k E A]

open Classical in
private def quadraticAction (t : A →+ A) (ht : Function.Involutive t)
    (h1 : t 1 = 1) (hm : ∀ x y, t (x * y) = t x * t y)
    (hs : ∀ (z : E) x, t (z • x) = c z • t x) (hc : ∀ x, c (c x) = x) (hne : c ≠ 1) :
    SemilinearAlgAction k E A where
  act g := if g = 1 then AddMonoidHom.id A else t
  one_act v := by simp
  mul_act g h v := by
    by_cases hg : g = 1
    · simp [hg]
    by_cases hh : h = 1
    · simp [hh]
    have he (f : E ≃ₐ[k] E) (hf : f ≠ 1) : f = c :=
      (conjugation_unique k E f hf).trans (conjugation_unique k E c hne).symm
    have hcc : g * h = 1 := by rw [he g hg, he h hh]; ext x; exact hc x
    simp [hg, hh, hcc, ht v]
  act_smul g z x := by
    by_cases hg : g = 1
    · simp [hg]
    have he := (conjugation_unique k E g hg).trans (conjugation_unique k E c hne).symm
    simp [hs, he, hne]
  act_one g := by split <;> simp [h1]
  act_mul g x y := by split <;> simp [hm]

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) E
local notation "σ" => quasiSplitInvolution n c hc

include hne in
omit [FiniteDimensional k E] in
private theorem unitaryEmbedding (B : Type) [CommRing B] [Nontrivial B] [Algebra k B]
    (b : PowerBasis k B) (hd : b.dim = n) :
    ∃ j : E ⊗[k] B →ₐ[E] Mat, Function.Injective j ∧
      ∀ (z : E) (x : B), j (c z ⊗ₜ[k] x) = σ (j (z ⊗ₜ[k] x)) := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let s : AlgebraInvolution k E := {
    linear := c.toLinearMap
    map_one := map_one c
    map_mul := fun x y => (map_mul c x y).trans (mul_comm _ _)
    involutive := hc }
  have hs : ∀ l, (fieldInvolution k E).bar l = s l := by
    intro l
    rw [fieldInvolution_bar, ← conjugation_unique k E c hne]
    rfl
  have h := HarrisClozel.exists_powerBasis_unitaryRegularRepresentation b s hs
  rw [hd] at h
  obtain ⟨j, hj, hj'⟩ := h
  refine ⟨j, hj, fun z x => (hj' z x).trans ?_⟩
  have hm := HarrisClozel.mapMatrix_maxWittAdjoint (AlgEquiv.refl : E ≃ₐ[k] E) s c hc
    (fun z => rfl) (j (z ⊗ₜ[k] x))
  simpa using hm

include hne in
private theorem realizeByDescent [Nontrivial A] [FiniteDimensional E A] [IsReduced A]
    (ρ : SemilinearAlgAction k E A) (hn : Module.finrank E A = n)
    (i : A →ₐ[E] Mat) (hi : Function.Injective i) (x : A) (hx : x * ρ.act c x = 1)
    (a : GeneralLinear n E) (ha : i x = a.val) :
    ∃ γ : (σ).unitary, IsConj a (γ : GeneralLinear n E) := by
  let B := ρ.fixedSubalgebra
  let : IsReduced B := isReduced_of_injective B.val Subtype.val_injective
  let : FiniteDimensional k B := ρ.finiteDimensional_fixedSubalgebra
  have hB : Module.finrank k B = n := ρ.finrank_fixedSubalgebra.trans hn
  obtain ⟨b⟩ := existsPowerBasis (k := k) B
  obtain ⟨j, hj, hj'⟩ := unitaryEmbedding c hc hne B b (b.finrank.symm.trans hB)
  let e : E ⊗[k] B ≃ₐ[E] A := ρ.descentAlgEquiv
  have hh (u : E ⊗[k] B) : j (e.symm (ρ.act c (e u))) = σ (j u) := by
    induction u using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb, map_add, apply_add]
    | tmul z y =>
      have hz : ρ.act c (e (z ⊗ₜ[k] y)) = e (c z ⊗ₜ[k] y) := by
        have htm (w : E) : e (w ⊗ₜ[k] y) = w • (y : A) := ρ.descentAlgEquiv_tmul w y
        rw [htm, htm, ρ.act_smul, (ρ.mem_fixedSubalgebra.mp y.property) c]
      rw [hz, e.symm_apply_apply, hj']
  have hx' : j (e.symm x) * σ (j (e.symm x)) = 1 := by
    rw [← hh, e.apply_symm_apply, ← map_mul, ← map_mul, hx, map_one, map_one]
  obtain ⟨g, hg⟩ := exists_conj_of_adjoin_eq_top b.adjoin_gen_eq_top hB
    (i.comp e.toAlgHom) j (hi.comp e.injective) hj
  have he : (g * a * g⁻¹).val = j (e.symm x) := by
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e.apply_symm_apply, ha,
      Units.val_mul] using hg (e.symm x)
  refine ⟨⟨g * a * g⁻¹, ((σ).mem_unitary_iff _).mpr ?_⟩, isConj_iff.mpr ⟨g, rfl⟩⟩
  rw [he]
  exact hx'

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Algebra.IsQuadraticExtension k E] [FiniteDimensional k E] [CharZero k] in
private theorem twist_smul (δ : GeneralLinear n E) (z : E) (x : Mat) :
    (σ).twistLinear δ (z • x) = c z • (σ).twistLinear δ x := by
  have hz : (z • x).map c = c z • x.map c := by
    ext i j
    simp [smul_eq_mul]
  have he : σ (z • x) = c z • σ x := by
    change antidiagonal n * ((z • x).map c)ᵀ * antidiagonal n =
      c z • (antidiagonal n * (x.map c)ᵀ * antidiagonal n)
    rw [hz, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
  rw [twistLinear_apply, twistLinear_apply, he, Matrix.mul_smul, Matrix.smul_mul]

include hne in
private theorem realizeRegular [NeZero n] (δ : GeneralLinear n E)
    (hδ : IsRegularSemisimple ((σ).twistedNorm δ)) :
    ∃ γ : (σ).unitary, IsConj ((σ).twistedNorm δ) (γ : GeneralLinear n E) := by
  classical
  let a := (σ).twistedNorm δ
  let C := AdjoinRoot a.val.charpoly
  let i : C →ₐ[E] Mat := charpolyRootEvaluation a.val
  obtain ⟨het, hn, hi, hr⟩ := regularMatrixCentralizerAlgebra E n a.val hδ
  let : Algebra.Etale E C := het
  let : IsReduced C := Algebra.FormallyUnramified.isReduced_of_field E C
  let : FiniteDimensional E C := .of_finrank_pos (hn.symm ▸ NeZero.pos n)
  let : Nontrivial C := Module.nontrivial_of_finrank_pos (R := E) (by rw [hn]; exact NeZero.pos n)
  let D := (σ).normCentralizer δ
  let f : C →ₐ[k] D := (i.restrictScalars k).codRestrict D fun x =>
    ((σ).mem_normCentralizer_iff δ _).mpr ((hr _).mp ⟨x, rfl⟩)
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => hi (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨x, hx⟩ := (hr y.val).mpr (((σ).mem_normCentralizer_iff δ _).mp y.property)
    exact ⟨x, Subtype.ext hx⟩
  let e := AlgEquiv.ofBijective f hf
  let τ := (σ).normCentralizerInvolution δ
  let t : C →+ C := e.symm.toAlgHom.toRingHom.toAddMonoidHom.comp
    (τ.linear.toAddMonoidHom.comp e.toAlgHom.toRingHom.toAddMonoidHom)
  have he (x : C) : e (t x) = τ (e x) := e.apply_symm_apply _
  have hi' (x : C) : i (t x) = (σ).twistLinear δ (i x) := congrArg Subtype.val (he x)
  have ht : Function.Involutive t := fun x => e.injective (by rw [he, he, apply_apply])
  have h1 : t 1 = 1 := e.injective (by rw [he, map_one, apply_one])
  have hm (x y : C) : t (x * y) = t x * t y := by
    apply e.injective
    rw [he, map_mul, apply_mul, mul_comm (t x), map_mul, he, he]
  have hs (z : E) (x : C) : t (z • x) = c z • t x := by
    apply hi
    change i _ = i _
    rw [hi', map_smul, twist_smul, map_smul, hi']
  let ρ := quadraticAction c t ht h1 hm hs hc hne
  let x : C := AdjoinRoot.root a.val.charpoly
  have hix : i x = a.val := charpolyRootEvaluation_root _
  have hx : x * ρ.act c x = 1 := by
    have hec : ρ.act c x = t x := by simp [ρ, quadraticAction, hne]
    apply hi
    change i _ = i _
    rw [hec, map_mul, hi', hix, map_one]
    exact (congrArg (a.val * ·) ((σ).twistLinear_twistedNorm δ)).trans a.val_inv
  exact realizeByDescent c hc hne ρ hn i hi x hx a hix

/-- Every regular norm class meets the quasi-split unitary group. -/
theorem harrisClozelRegularNormRealization : HarrisClozelRegularNormRealizationStatement := by
  intro k _ _ _ _ _ E _ _ _ _ _ _ _ hdim c hc hne n δ hδ
  let : Algebra.IsQuadraticExtension k E := { finrank_eq_two' := hdim }
  by_cases hn : n = 0
  · subst n
    exact ⟨1, isConj_iff.mpr ⟨1, Subsingleton.elim _ _⟩⟩
  let : NeZero n := ⟨hn⟩
  exact realizeRegular c hc hne δ hδ

end Langlands.Shimura.ClozelPadicPlace
