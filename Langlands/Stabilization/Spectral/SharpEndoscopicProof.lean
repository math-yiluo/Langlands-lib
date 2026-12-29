import Langlands.Stabilization.Spectral.SharpEndoscopic
import Langlands.Stabilization.Spectral.SharpLevelsProof

/-! # Sharp projections and transferred tensors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open Global GroupScheme Sharp

universe w z

namespace Sharp

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {A : GlobalAction.{w} D} {M : Type z} [AddCommGroup M] [Module ℂ M]
  {T : TraceAction A M} {ram r V U : Finset (Place F)}
  {B : TensorSystem T ram} {E : EndoscopicCharacter B r} {L : M →ₗ[ℂ] ℂ}

def GlobalAction.raiseLevel (A : GlobalAction D) (h : V ⊆ U) (χ : A.C V) : A.C U :=
  ⟨χ.val, χ.property.1, χ.property.2.1, χ.property.2.2.1, by
    intro k hk
    apply χ.property.2.2.2
    refine ⟨fun u hu => hk.1 u (h hu), ?_⟩
    intro u _
    by_cases hu : u ∈ U
    · rw [hk.1 u hu]
      exact (A.K u).one_mem
    · exact hk.2 u hu⟩

namespace EndoscopicCharacter.FactorsThrough

variable (hL : E.FactorsThrough L)

include hL

theorem vanishes (hr : ram ⊆ V) (ha : ¬ r ⊆ V) (f : A.Factors V) :
    L (B.tensor V f) = 0 := by
  obtain ⟨u, hu, hv⟩ := Finset.not_subset.mp ha
  have h : V ⊆ V ∪ r := Finset.subset_union_left
  rw [← B.refine_level hr h f]
  apply hL _ (hr.trans h) Finset.subset_union_right _ ⟨u, Finset.mem_union_right V hu⟩
  simp only [GlobalAction.enlarge, dite_eq_right hv]
  exact E.ramified u hu (fun h' => hv (hr h'))

theorem update (hr : ram ⊆ V) (ha : r ⊆ V) (f : A.Factors V) (u : V)
    (x y : A.Factor u) (he : (B.transfer u).T x (E.index u) = (B.transfer u).T y (E.index u)) :
    L (B.tensor V (Function.update f u x)) = L (B.tensor V (Function.update f u y)) := by
  have hz := hL V hr ha (Function.update f u (x - y)) u (by
    rw [Function.update_self, map_sub, Pi.sub_apply, he, sub_self])
  rwa [MultilinearMap.map_update_sub, map_sub, sub_eq_zero] at hz

theorem congr (hr : ram ⊆ V) (ha : r ⊆ V) (f g : A.Factors V)
    (he : ∀ u : V, (B.transfer u).T (f u) (E.index u) = (B.transfer u).T (g u) (E.index u)) :
    L (B.tensor V f) = L (B.tensor V g) := by
  have hp (S : Finset ↥V) : L (B.tensor V (S.piecewise f g)) = L (B.tensor V g) := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | @insert u S hu ih =>
      rw [Finset.piecewise_insert, hL.update hr ha _ u _ _ (he u)]
      have hg : S.piecewise f g u = g u := Finset.piecewise_eq_of_notMem _ _ _ hu
      rw [← hg, Function.update_eq_self, ih]
  simpa only [Finset.piecewise_univ] using hp Finset.univ

theorem covariance (hr : ram ⊆ V) (f : A.Factors V) (u : V) (a : Local D u) :
    L (T.act (A.single u a) (B.tensor V f)) =
      (A.component E.character u a : ℂ)⁻¹ * L (B.tensor V f) := by
  rw [B.equivariant hr]
  by_cases ha : r ⊆ V
  · let c := (A.component E.character u a : ℂ)⁻¹
    have hc : (B.transfer u).T ((A.action u).act a (f u)) (E.index u) =
        (B.transfer u).T (c • f u) (E.index u) := by
      rw [(B.transfer u).transfer_act, map_smul, Pi.smul_apply]
      simp only [c, E.component]
    rw [hL.update hr ha f u _ _ hc, MultilinearMap.map_update_smul, Function.update_eq_self,
      map_smul, smul_eq_mul]
  · rw [hL.vanishes hr ha, hL.vanishes hr ha, mul_zero]

theorem select (hr : ram ⊆ V) (hv : A.Large V) (f : A.Factors V) (χ : A.C V) :
    L (B.tensor V (B.globalProject χ f)) =
      if E.character.val = χ.val then L (B.tensor V f) else 0 := by
  by_cases ha : r ⊆ V
  · let ψ := A.raiseLevel ha E.character
    have ht (u : V) : (B.transfer u).T (B.globalProject χ f u) (E.index u) =
        if A.locals V ψ u = A.locals V χ u then (B.transfer u).T (f u) (E.index u) else 0 := by
      have he : (B.transfer u).omegaSharp (E.index u) = A.locals V ψ u :=
        Subtype.ext (E.component u).symm
      exact ((B.transfer u).transfer_project (B.reps u) (f u) (A.locals V χ u)
        (E.index u)).trans (by rw [he])
    by_cases he : E.character.val = χ.val
    · have he' : ψ = χ := Subtype.ext he
      rw [ite_eq_left he]
      apply hL.congr hr ha
      intro u
      rw [ht u, he', ite_eq_left rfl]
    · rw [ite_eq_right he]
      have hn : A.locals V ψ ≠ A.locals V χ := fun h =>
        he (congrArg Subtype.val (A.locals_injective Finset.Subset.rfl hv h))
      obtain ⟨u, hu⟩ := Function.ne_iff.mp hn
      exact hL V hr ha _ u ((ht u).trans (ite_eq_right hu))
  · rw [hL.vanishes hr ha, hL.vanishes hr ha, ite_self]

theorem decompose (hr : ram ⊆ V) (hv : A.Large V) (f : A.Factors V) :
    L (B.tensor V f) = ∑' χ : A.C V, L (B.tensor V (B.globalProject χ f)) := by
  by_cases ha : r ⊆ V
  · let ψ := A.raiseLevel ha E.character
    rw [tsum_eq_single ψ]
    · rw [hL.select hr hv, ite_eq_left (show E.character.val = ψ.val from rfl)]
    · intro χ hn
      rw [hL.select hr hv, ite_eq_right (fun he => hn (Subtype.ext he.symm))]
  · simp only [hL.vanishes hr ha, tsum_zero]

theorem insert_units (hr : ram ⊆ V) (h : V ⊆ U) (hv : A.Large V)
    (f : A.Factors V) (χ : A.C V) :
    L (B.tensor V (B.globalProject χ f)) =
      L (B.tensor U (B.globalProject χ (GlobalAction.enlarge B.unit U f))) := by
  change _ = L (B.tensor U (B.globalProject (A.raiseLevel h χ) (GlobalAction.enlarge B.unit U f)))
  rw [hL.select hr hv, hL.select (hr.trans h) (A.large_mono h hv), B.refine_level hr h]
  rfl

end EndoscopicCharacter.FactorsThrough
end Sharp

theorem sharpEndoscopic : SharpEndoscopicStatement.{w,z} := by
  intro F _ _ G _ _ D A M _ _ T ram r B E L hL V U hr h hv f
  exact ⟨fun hn => hL.vanishes hr hn f, hL.covariance hr f, hL.select hr hv f,
    hL.decompose hr hv f, hL.insert_units hr h hv f⟩

end Langlands.Stabilization.Spectral
