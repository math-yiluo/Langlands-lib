import Langlands.Global.SimilitudeSliceEquiv
import Langlands.Shimura.Unitary.RealPositivity
import Mathlib.RingTheory.Flat.Equalizer

/-! # Real similitude trace density under algebra equivalence -/

noncomputable section

open MeasureTheory Filter
open scoped Nat TensorProduct Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global

variable {A B : Type} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B]
  (σ : AlgebraInvolution ℚ A) (τ : AlgebraInvolution ℚ B)

private abbrev skewOver (R : Type) [CommRing R] [Algebra ℚ R] :
    Submodule R (R ⊗[ℚ] A) :=
  LinearMap.ker ((σ.baseChange R).linear + LinearMap.id)

private theorem mem_skewOver {R : Type} [CommRing R] [Algebra ℚ R] (x : R ⊗[ℚ] A) :
    x ∈ skewOver σ R ↔ σ.baseChange R x = -x := by
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, eq_neg_iff_add_eq_zero]

private theorem skewOver_linearEquiv {R : Type} [CommRing R] [Algebra ℚ R]
    (e : (R ⊗[ℚ] A) ≃ₐ[R] (R ⊗[ℚ] B))
    (he : ∀ x, e (σ.baseChange R x) = τ.baseChange R (e x)) :
    (skewOver σ R).map e.toLinearMap = skewOver τ R := by
  apply Submodule.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Submodule.mem_map, mem_skewOver]
  constructor
  · rintro ⟨z, hz, h⟩
    change e z = e x at h
    have hzx : z = x := e.injective h
    subst z
    rw [← he, ← _root_.map_neg, (mem_skewOver σ x).mp hz]
  · intro hx
    refine ⟨x, (mem_skewOver σ x).mpr (e.injective ?_), rfl⟩
    rw [he, _root_.map_neg, hx]

private theorem realSkew_eq_skewOver : σ.realSkew = skewOver σ ℝ := by
  exact Submodule.ext (fun x => (mem_skewOver σ x).symm)

private theorem finrank_skewOver [Module.Finite ℚ A] (R : Type)
    [CommRing R] [Nontrivial R] [Algebra ℚ R] :
    Module.finrank R (skewOver σ R) = Module.finrank ℚ (LinearMap.ker (σ.linear + LinearMap.id)) := by
  let L := LinearMap.ker (σ.linear + LinearMap.id)
  have hbase : L.baseChange R =
      LinearMap.ker (LinearMap.baseChange R (σ.linear + LinearMap.id)) := by
    change (LinearMap.ker (σ.linear + LinearMap.id)).baseChange R =
      LinearMap.ker (LinearMap.baseChange R (σ.linear + LinearMap.id))
    exact (Module.Flat.ker_lTensor_eq R R (σ.linear + LinearMap.id)).symm
  have h : L.baseChange R = skewOver σ R := by
    rw [hbase, LinearMap.baseChange_add, LinearMap.baseChange_id]
    rfl
  let b := ((Module.finBasis ℚ L).baseChange R).map (Submodule.toBaseChange.toLinearEquiv R L)
  rw [← h, Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- An intertwiner over the finite adeles identifies the dimensions of the
real skew subspaces. The skew equation commutes with flat base change. -/
theorem finrank_realSkew_eq_of_finiteAdelic_intertwiner [Module.Finite ℚ A] [Module.Finite ℚ B]
    (e : (FiniteAdeles ℚ ⊗[ℚ] A) ≃ₐ[FiniteAdeles ℚ] (FiniteAdeles ℚ ⊗[ℚ] B))
    (he : ∀ x, e (σ.baseChange (FiniteAdeles ℚ) x) = τ.baseChange (FiniteAdeles ℚ) (e x)) :
    Module.finrank ℝ σ.realSkew = Module.finrank ℝ τ.realSkew := by
  let v : FinitePlace ℚ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩
  let : Nontrivial (FiniteAdeles ℚ) :=
    (RestrictedProduct.evalRingHom (FiniteCompletion ℚ) v).domain_nontrivial
  have h := (e.toLinearEquiv.ofSubmodules _ _ (skewOver_linearEquiv σ τ e he)).finrank_eq
  rw [realSkew_eq_skewOver σ, realSkew_eq_skewOver τ, finrank_skewOver σ ℝ, finrank_skewOver τ ℝ]
  simpa only [finrank_skewOver] using h

section Density

variable [Module.Finite ℚ A] [Module.Finite ℚ B]

local notation "AR" => ℝ ⊗[ℚ] A
local notation "BR" => ℝ ⊗[ℚ] B

private def realSliceExpBox {d : ℕ} (b : Module.Basis (Fin d) ℝ σ.realSkew) (ε : ℝ) :
    Set σ.realSlice :=
  letI : TopologicalSpace AR := moduleTopology ℝ AR
  letI : IsTopologicalRing AR := IsModuleTopology.isTopologicalRing ℝ AR
  {g | ((σ.baseChange ℝ).underlyingUnit g.val : AR) ∈
    (fun X : σ.realSkew => NormedSpace.exp (X : AR)) '' {X | ∀ i, |b.repr X i| < ε}}

private def realSliceGram {d : ℕ} (b : Module.Basis (Fin d) ℝ σ.realSkew) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => LinearMap.trace ℝ AR (LinearMap.mulLeft ℝ ((b i : AR) * (b j : AR)))

private theorem sliceTraceDensity_tendsto_basis {μ : Measure σ.realSlice} {c : ℝ}
    (h : σ.HasSliceTraceDensity μ c) {d : ℕ} (b : Module.Basis (Fin d) ℝ σ.realSkew) :
    Tendsto (fun ε : ℝ => (μ (realSliceExpBox σ b ε)).toReal / (2 * ε) ^ d) (𝓝[>] 0)
      (𝓝 (c * Real.sqrt |(realSliceGram σ b).det|)) := by
  have hd : d = Module.finrank ℝ σ.realSkew := by
    simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis b).symm
  subst d
  exact h b

private theorem map_moduleExp_equiv (e : AR ≃ₐ[ℝ] BR) (x : AR) :
    letI : TopologicalSpace AR := moduleTopology ℝ AR
    letI : TopologicalSpace BR := moduleTopology ℝ BR
    letI : IsTopologicalRing AR := IsModuleTopology.isTopologicalRing ℝ AR
    letI : IsTopologicalRing BR := IsModuleTopology.isTopologicalRing ℝ BR
    e (NormedSpace.exp x) = NormedSpace.exp (e x) := by
  let : TopologicalSpace AR := moduleTopology ℝ AR
  let : TopologicalSpace BR := moduleTopology ℝ BR
  let : IsTopologicalRing AR := IsModuleTopology.isTopologicalRing ℝ AR
  let : IsTopologicalRing BR := IsModuleTopology.isTopologicalRing ℝ BR
  let a := coordinateEquiv ℝ (Module.finBasis ℚ A)
  let b := coordinateEquiv ℝ (Module.finBasis ℚ B)
  let : T2Space AR := T2Space.of_injective_continuous a.injective a.continuous
  let : T2Space BR := T2Space.of_injective_continuous b.injective b.continuous
  let f : AR ≃L[ℝ] BR :=
    { e.toLinearEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }
  change e (NormedSpace.exp x) = NormedSpace.exp (e x)
  simp only [NormedSpace.exp_eq_tsum ℝ]
  change f (∑' (i : ℕ), ((i ! : ℝ)⁻¹) • x ^ i) = _
  rw [f.map_tsum]
  exact tsum_congr fun i => by
    change e (((i ! : ℝ)⁻¹) • x ^ i) = _
    rw [map_smul, _root_.map_pow]

set_option backward.isDefEq.respectTransparency false in
/-- Trace density on the real slice is preserved by an involution-intertwining
real algebra equivalence. -/
theorem HasSliceTraceDensity.map_of_algEquiv (e : AR ≃ₐ[ℝ] BR)
    (he : ∀ x, e (σ.baseChange ℝ x) = τ.baseChange ℝ (e x))
    {μ : Measure σ.realSlice} {c : ℝ} (h : σ.HasSliceTraceDensity μ c) :
    τ.HasSliceTraceDensity (μ.map (similitudeRealSliceEquiv σ τ e he)) c := by
  let f := (similitudeRealSliceEquiv σ τ e he).toHomeomorph.toMeasurableEquiv
  have hskew : σ.realSkew.map e.toLinearMap = τ.realSkew := by
    rw [realSkew_eq_skewOver σ, realSkew_eq_skewOver τ]
    exact skewOver_linearEquiv σ τ e he
  let eL := e.toLinearEquiv.ofSubmodules σ.realSkew τ.realSkew hskew
  intro b
  let a := b.map eL.symm
  have hae (x : τ.realSkew) : e (eL.symm x : AR) = (x : BR) :=
    congrArg Subtype.val (eL.apply_symm_apply x)
  have ha (i : Fin (Module.finrank ℝ τ.realSkew)) : e (a i : AR) = (b i : BR) := hae (b i)
  have hgram : realSliceGram σ a = realSliceGram τ b := by
    apply Matrix.ext
    intro i j
    change LinearMap.trace ℝ AR (LinearMap.mulLeft ℝ ((a i : AR) * (a j : AR))) =
      LinearMap.trace ℝ BR (LinearMap.mulLeft ℝ ((b i : BR) * (b j : BR)))
    rw [← trace_mulLeft_algEquiv e, _root_.map_mul, ha, ha]
  have hbox (ε : ℝ) : f ⁻¹' realSliceExpBox τ b ε = realSliceExpBox σ a ε := by
    let : TopologicalSpace AR := moduleTopology ℝ AR
    let : TopologicalSpace BR := moduleTopology ℝ BR
    let : IsTopologicalRing AR := IsModuleTopology.isTopologicalRing ℝ AR
    let : IsTopologicalRing BR := IsModuleTopology.isTopologicalRing ℝ BR
    ext g
    let x := ((σ.baseChange ℝ).underlyingUnit g.val : AR)
    change e x ∈ (fun Y : τ.realSkew => NormedSpace.exp (Y : BR)) ''
         {Y | ∀ i, |b.repr Y i| < ε} ↔
      x ∈ (fun X : σ.realSkew => NormedSpace.exp (X : AR)) ''
        {X | ∀ i, |a.repr X i| < ε}
    constructor
    · rintro ⟨Y, hY, hy⟩
      refine ⟨eL.symm Y, ?_, e.injective ?_⟩
      · simpa only [Set.mem_ofPred_eq, a, Module.Basis.map_repr, LinearEquiv.trans_apply,
          LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply] using hY
      · rw [map_moduleExp_equiv, hae]
        exact hy
    · rintro ⟨X, hX, hx⟩
      refine ⟨eL X, ?_, ?_⟩
      · simpa only [Set.mem_ofPred_eq, a, Module.Basis.map_repr, LinearEquiv.trans_apply,
          LinearEquiv.symm_symm] using hX
      · have hv : e (X : AR) = (eL X : BR) := rfl
        change NormedSpace.exp (eL X : BR) = e x
        rw [← hv, ← map_moduleExp_equiv]
        exact congrArg e hx
  have hh := sliceTraceDensity_tendsto_basis σ h a
  change Tendsto (fun ε : ℝ => ((μ.map f) (realSliceExpBox τ b ε)).toReal /
    (2 * ε) ^ Module.finrank ℝ τ.realSkew) (𝓝[>] 0) (𝓝 (c * Real.sqrt |(realSliceGram τ b).det|))
  simpa only [MeasurableEquiv.map_apply, hbox, hgram] using hh

end Density

end Langlands.Shimura.AlgebraInvolution
