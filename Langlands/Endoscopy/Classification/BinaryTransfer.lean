import Langlands.Endoscopy.Classification.BinaryCharacters
import Langlands.Representation.Hecke.NormalizedIndicator

/-! # A principal transfer criterion for the split binary packet -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Correspondence Langlands.Weil.Local Parameter LocalKind Langlands.Hecke

universe u v w i g r o a
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- Translate the Haar-normalized indicator inside the identity subgroup. -/
def LocalGroup.torusTest (H : LocalGroup.{g}) (K : OpenSubgroup H.X)
    (hk : IsCompact (K : Set H.X)) (hle : K ≤ H.identity) (t : H.identity.toSubgroup) :
    H.IdentityTest := by
  refine ⟨TestFunction.leftTranslate t.val (HeckeAlgebra.normalizedIndicator H.haar K hk), ?_⟩
  intro x hx
  have hn : t.val⁻¹ * x ∉ (K : Set H.X) := by
    intro h
    apply hx
    have he := H.identity.mul_mem t.property (hle h)
    rw [mul_inv_cancel_left] at he
    exact he
  change HeckeAlgebra.normalizedIndicator H.haar K hk (t.val⁻¹ * x) = 0
  rw [HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_notMem hn, mul_zero]

/-- At cofinally many compact open levels, compare the twisted character on
matching tests to the two-dimensional Weil trace in torus coordinates. -/
def LocalSystem.BinaryTransfer (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (e : ReciprocityCandidate F) (ψ : (binaryIndex F).Param) : Prop :=
  let B := L.table none
  let x := (binaryIndex F).key ψ
  let H := B.group x
  let T := (L.transfer none).L x
  ∃ (D : BinaryCoordinate F H) (A : ARep nonarchimedean (localWeilGroup F) 2),
    aClassOf A = ψ.val ∧ ∀ J : OpenSubgroup H.X, ∃ (K : OpenSubgroup H.X)
      (hk : IsCompact (K : Set H.X)) (hle : K ≤ H.identity), K ≤ J ∧
        ∀ w, ∃ f, T.matching T.principal f
          (H.torusTest K hk hle (D.identify (D.chart (reciprocityHom F e w)))) ∧
          ((B.C.kind (B.P x).group).index : ℂ) * T.extendedTheta f =
            LinearMap.trace ℂ _ (wdCoordinates.{0} 2 (aWeil A.val w).val)

/-- The principal relation recovers the individual weights, including at
repeated occurrences, from the single twisted trace comparison. -/
def BinaryTransferStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F)) (e : ReciprocityCandidate F)
    (ψ : (binaryIndex F).Param), (binaryIndex F).Tempered ψ →
      ((L.table none).group ((binaryIndex F).key ψ)).AbelianIndexTwo →
      (L.transfer none).ECR1 ((binaryIndex F).key ψ) → L.BinaryTransfer F e ψ →
        L.BinaryLines F e ψ ∧ L.TemperedTests (binaryIndex F) ψ

end Langlands.Endoscopy.Classification
