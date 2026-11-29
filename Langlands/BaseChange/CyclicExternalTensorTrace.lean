import Langlands.BaseChange.ExternalTensorTwistedCharacter
import Langlands.BaseChange.SplitPlace
import Langlands.LinearAlgebra.CyclicTensorTrace
import Langlands.Representation.Hecke.FiniteRankAction

/-! # The cyclic trace of a product test -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.HarmonicAnalysis
open scoped TensorProduct

universe uG uV

private theorem integratedAction_convolutionProduct {G : Type uG} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    {m : ℕ} (ψ : Fin (m + 1) → SchwartzBruhat G) :
    Hecke.integratedAction μ ρ hρ (convolutionProduct μ ψ) =
      (List.ofFn fun i => Hecke.integratedAction μ ρ hρ (ψ i)).prod := by
  induction m with
  | zero =>
    simp [convolutionProduct_zero, List.ofFn_succ]
  | succ m ih =>
    rw [convolutionProduct_succ, List.ofFn_succ, List.prod_cons]
    ext v
    rw [Hecke.integratedAction_convolution, ih]
    rfl

/-- The cyclic trace of the external tensor power on a pure product test is
the ordinary trace of the ordered convolution. -/
def CyclicExternalTensorTraceStatement : Prop :=
  ∀ (G : Type uG) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (V : Type uV) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : IsAdmissible ρ) (m : ℕ) (ψ : Fin (m + 1) → SchwartzBruhat G),
    let π := FiniteTensor.external (fun _ : Fin (m + 1) => ρ)
    let hπ := FiniteTensor.isAdmissible_external (fun _ : Fin (m + 1) => ρ) (fun _ => hρ)
    let S := PiTensorProduct.reindex ℂ (fun _ : Fin (m + 1) => V) (finRotate (m + 1)).symm
    twistedDistribution (Measure.pi fun _ : Fin (m + 1) => μ) π hπ S.toLinearMap
      (SchwartzBruhat.piTensor ψ) =
      Character.distribution μ ρ hρ (convolutionProduct μ ψ)

/-- Factor the integrated operators through a common finite-dimensional
fixed space, then apply the cyclic tensor trace identity on that space. -/
theorem cyclicExternalTensorTrace : CyclicExternalTensorTraceStatement.{uG, uV} := by
  classical
  intro G _ _ _ _ _ _ _ _ _ μ _ V _ _ ρ hρ m ψ π hπ S
  let t (i : Fin (m + 1)) := Hecke.integratedAction μ ρ hρ.1 (ψ i)
  obtain ⟨K, _, _, hK, hrange⟩ := Hecke.exists_common_finiteDimensional_fixedVectors
    μ ρ hρ (Finset.univ.image ψ) ⊤
  let W := fixedVectors ρ K.toSubgroup
  have : FiniteDimensional ℂ W := hK
  let g : W →ₗ[ℂ] V := W.subtype
  have ht (i : Fin (m + 1)) : (t i).range ≤ W :=
    hrange (ψ i) (Finset.mem_image_of_mem ψ (Finset.mem_univ i))
  let f (i : Fin (m + 1)) : V →ₗ[ℂ] W :=
    (t i).codRestrict W (fun x => ht i (LinearMap.mem_range_self _ x))
  let q (i : Fin (m + 1)) : Module.End ℂ W := (f i).comp g
  have hcomm (L : List (Fin (m + 1))) :
      (L.map t).prod.comp g = g.comp (L.map q).prod := by
    induction L with
    | nil =>
      change LinearMap.id.comp g = g.comp LinearMap.id
      simp
    | cons i L ih =>
      simp only [List.map_cons, List.prod_cons, Module.End.mul_eq_comp, LinearMap.comp_assoc, ih]
      rfl
  have hprod : (List.ofFn t).prod.comp g = g.comp (List.ofFn q).prod := by
    simpa only [List.map_ofFn, Function.comp_id] using hcomm (List.ofFn id)
  let T := Character.finiteRankIntegratedAction μ ρ hρ (convolutionProduct μ ψ)
  have hT : T.val = (List.ofFn t).prod := integratedAction_convolutionProduct μ ρ hρ.1 ψ
  have hhead : (List.ofFn t).prod = t 0 * (List.ofFn (Fin.tail t)).prod := by
    simp only [Fin.tail_def, List.ofFn_succ, List.prod_cons]
  have hTW : T.val.range ≤ W := by
    rw [hT, hhead, Module.End.mul_eq_comp]
    exact (LinearMap.range_comp_le_range _ _).trans (ht 0)
  have hordinary : Character.distribution μ ρ hρ (convolutionProduct μ ψ) =
      LinearMap.trace ℂ W (List.ofFn q).prod := by
    rw [Character.distribution_apply]
    change FiniteRankEnd.trace T = _
    rw [FiniteRankEnd.trace_eq_subspace T W hTW]
    congr 1
    ext x
    change T.val (g x) = g ((List.ofFn q).prod x)
    rw [hT]
    exact LinearMap.congr_fun hprod x
  let ν := Measure.pi fun _ : Fin (m + 1) => μ
  let Φ := SchwartzBruhat.piTensor ψ
  have hupper : Hecke.integratedAction ν π hπ.1 Φ = PiTensorProduct.map t := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simpa only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod] using
      integratedAction_external_tprod (fun _ : Fin (m + 1) => μ) (fun _ => ρ)
        (fun _ => hρ.1) ψ v
  rw [hordinary, twistedDistribution_apply]
  have hfactor :
      (⟨(Character.finiteRankIntegratedAction ν π hπ Φ).val.comp S.toLinearMap,
        (Character.finiteRankIntegratedAction ν π hπ Φ).property.comp_right S.toLinearMap⟩ :
        finiteRankEnd (⨂[ℂ] _ : Fin (m + 1), V)) =
        FiniteRankEnd.ofFactorization ((PiTensorProduct.map f).comp S.toLinearMap)
          (PiTensorProduct.map fun _ => g) := by
    apply Subtype.ext
    change (Hecke.integratedAction ν π hπ.1 Φ).comp S.toLinearMap =
      (PiTensorProduct.map fun _ => g).comp ((PiTensorProduct.map f).comp S.toLinearMap)
    rw [hupper, ← LinearMap.comp_assoc, ← PiTensorProduct.map_comp]
    rfl
  rw [hfactor]
  exact FiniteRankEnd.trace_factorized_cyclicTensor f g

end Langlands.BaseChange
