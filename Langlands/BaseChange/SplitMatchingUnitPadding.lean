import Langlands.BaseChange.CyclicProductNormCoordinates
import Langlands.BaseChange.EllipticSupport
import Langlands.BaseChange.SplitMatching
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Representation.Hecke.LocalUnitsProof

/-! # Split matching with compact open convolution units -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.HarmonicAnalysis

universe u

private theorem splitAssociatedNorm_orderedProduct {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] {n l : ℕ} (δ : GeneralLinear n (Fin (l + 1) → F)) :
    IsNormAssociated (splitCyclicShift F (l + 1)) (l + 1) δ
      (List.ofFn (splitGLCoordinates F n (l + 1) δ)).prod := by
  let c : (Fin (l + 1) → F) ≃ₐ[F] (Fin (l + 1) → F) := AlgEquiv.refl
  have hc : Continuous c := continuous_id
  have hc' : Continuous c.symm := continuous_id
  let σ := splitCyclicShift F (l + 1)
  have hshift (x : Fin (l + 1) → F) (i : Fin l) : c (σ x) i.castSucc = c x i.succ := by
    change x (finRotate (l + 1) i.castSucc) = x i.succ
    exact congrArg x (show finRotate (l + 1) i.castSucc = i.succ from finRotate_of_lt i.isLt)
  have hwrap (x : Fin (l + 1) → F) : c (σ x) (Fin.last l) = (1 : F ≃ₐ[F] F) (c x 0) := by
    change x (finRotate (l + 1) (Fin.last l)) = x 0
    rw [finRotate_last]
  let y := (List.ofFn (splitGLCoordinates F n (l + 1) δ)).prod
  have hcoord : cyclicProductGLCoordinates (n := n) c hc hc' δ =
      splitGLCoordinates F n (l + 1) δ := by
    funext i
    ext a b
    rw [cyclicProductGLCoordinates_apply_apply]
    rfl
  have hperiod : σ ^ ((l + 1) * 1) = 1 := by
    simpa only [mul_one, σ] using (isCyclicAlgebra_splitCyclicShift F l).pow_eq_one
  have h := (cyclicProductGLCoordinates_normAssociated_iff c hc hc' hshift hwrap 1 hperiod δ y).mpr
  rw [hcoord] at h
  have hy : IsNormAssociated (1 : F ≃ₐ[F] F) 1 y y := by
    refine ⟨1, ?_⟩
    rw [show (1 : ℕ) = 0 + 1 by rfl, cyclicNorm_succ, cyclicNorm_zero, pow_zero,
      entrywiseAut_one_apply, one_mul, inv_one, one_mul, mul_one]
    ext a b
    simp [baseChange_apply_apply]
  simpa only [mul_one, σ, y] using h hy

/-- Every local test is the convolution of a split family with that test
in its first coordinate and compact open units in the other coordinates.
The corresponding split tensor is concordant and preserves elliptic support. -/
def SplitMatchingUnitPaddingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n l : ℕ),
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    letI : MeasurableSpace (GeneralLinear n (Fin (l + 1) → F)) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    haveI : BorelSpace (GeneralLinear n (Fin (l + 1) → F)) := ⟨rfl⟩
    ∀ (μF : Measure (GeneralLinear n F)) [μF.IsHaarMeasure]
      (μE : Measure (GeneralLinear n (Fin (l + 1) → F))) [μE.IsHaarMeasure],
      IsSplitProductHaar μF μE →
      ∀ f : SchwartzBruhat (GeneralLinear n F),
        ∃ ψ : Fin (l + 1) → SchwartzBruhat (GeneralLinear n F),
          ψ 0 = f ∧ convolutionProduct μF ψ = f ∧
          AreConcordant (splitCyclicShift F (l + 1)) (l + 1) μF μE
            (splitTensor fun i => (ψ i : GeneralLinear n F → ℂ)) f ∧
          (IsEllipticSupported (f : GeneralLinear n F → ℂ) →
            IsSigmaEllipticSupported (splitCyclicShift F (l + 1)) (l + 1)
              (splitTensor fun i => (ψ i : GeneralLinear n F → ℂ)))

/-- A common compact open bi-invariance subgroup supplies the unit padding.
On the support of the tensor the product of the other coordinates belongs to
that subgroup, so the first test has the same nonzero value at the norm. -/
theorem splitMatchingUnitPadding : SplitMatchingUnitPaddingStatement.{u} := by
  classical
  intro F _ _ _ _ n l μF _ μE hμE hμ f
  let G := GeneralLinear n F
  let _ : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  obtain ⟨K, _, hK, hKf⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G {f} ⊤
  have hright := (hKf f (by simp)).2
  let e : SchwartzBruhat G := Hecke.HeckeAlgebra.normalizedIndicator μF K hK
  have hee : Hecke.TestFunction.convolution μF e e = e :=
    Hecke.HeckeAlgebra.normalizedIndicator_idempotent μF K hK
  have hfe : Hecke.TestFunction.convolution μF f e = f :=
    Hecke.HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant μF K hK f hright
  have hunit (m : ℕ) : convolutionProduct μF (fun _ : Fin (m + 1) => e) = e := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [convolutionProduct_succ, show Fin.tail (fun _ : Fin (m + 2) => e) =
        (fun _ : Fin (m + 1) => e) from rfl, ih, hee]
  let ψ : Fin (l + 1) → SchwartzBruhat G := Fin.cases f fun _ => e
  have hconv : convolutionProduct μF ψ = f := by
    cases l with
    | zero => rfl
    | succ l =>
      rw [convolutionProduct_succ, show Fin.tail ψ = (fun _ : Fin (l + 1) => e) from
        funext fun i => Fin.cases_succ i, hunit]
      exact hfe
  have hcon := (splitMatching F n l μF).2 μE hμE hμ ψ
  rw [hconv] at hcon
  refine ⟨ψ, Fin.cases_zero, hconv, hcon, ?_⟩
  intro hf δ hδ
  let z := splitGLCoordinates F n (l + 1) δ
  have hp (i : Fin (l + 1)) : ψ i (z i) ≠ 0 := by
    intro hi
    apply hδ
    simp only [splitTensor_apply, ← splitGLCoordinates_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hmem (i : Fin l) : z i.succ ∈ K := by
    by_contra hnot
    have hne := hp i.succ
    rw [show ψ i.succ = e from Fin.cases_succ i] at hne
    change Hecke.HeckeAlgebra.normalizedIndicator μF K hK (z i.succ) ≠ 0 at hne
    rw [Hecke.HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_notMem hnot, mul_zero] at hne
    exact hne rfl
  have hprod : (List.ofFn fun i : Fin l => z i.succ).prod ∈ K :=
    K.toSubgroup.list_prod_mem (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact hmem i)
  have hvalue : f ((List.ofFn z).prod) ≠ 0 := by
    rw [List.ofFn_succ, List.prod_cons, hright ⟨_, hprod⟩]
    exact hp 0
  exact ⟨_, splitAssociatedNorm_orderedProduct δ, hf _ hvalue⟩

end Langlands.BaseChange
