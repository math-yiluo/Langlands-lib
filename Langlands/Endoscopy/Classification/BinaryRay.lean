import Langlands.Endoscopy.Classification.BinaryTable

/-! # Split binary transfer along translates of one ray -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Correspondence Langlands.Weil.Local Parameter LocalKind Langlands.Aubert.Twisted
universe u v w i g r o a
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- The two translates with the normalization of the reflection average. -/
def LocalGroup.torusAverage (H : LocalGroup.{g}) (K : OpenSubgroup H.X)
    (hk : IsCompact (K : Set H.X)) (hle : K ≤ H.identity) (t : H.identity.toSubgroup) :
    H.IdentityTest := by
  let f := H.torusTest K hk hle t
  let h := H.torusTest K hk hle t⁻¹
  refine ⟨(2 : ℂ)⁻¹ • (f.val + h.val), ?_⟩
  intro x hx
  change (2 : ℂ)⁻¹ * (f.val x + h.val x) = 0
  rw [f.property x hx, h.property x hx, add_zero, mul_zero]

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F)) (e : ReciprocityCandidate F)
    (ψ : (binaryIndex F).Param)

/-- The same level works for all translates. The starting exponent may depend
on the translate. Matching may use the average or the original test. -/
def BinaryRay : Prop :=
  let B := L.table none
  let x := (binaryIndex F).key ψ
  let H := B.group x
  let T := (L.transfer none).L x
  ∃ (D : BinaryCoordinate F H) (A : ARep nonarchimedean (localWeilGroup F) 2)
      (z : localWeilGroup F), aClassOf A = ψ.val ∧
    ∀ J : OpenSubgroup H.X, ∃ (K : OpenSubgroup H.X)
      (hk : IsCompact (K : Set H.X)) (hle : K ≤ H.identity), K ≤ J ∧
        ∀ w, ∃ N : ℕ, ∀ n ≥ N,
          let y := w * z ^ n
          let t := D.identify (D.chart (reciprocityHom F e y))
          ∃ f, (T.matching T.principal f (H.torusAverage K hk hle t) ∨
                T.matching T.principal f (H.torusTest K hk hle t)) ∧
            ((B.C.kind (B.P x).group).index : ℂ) * T.extendedTheta f =
              LinearMap.trace ℂ _ (wdCoordinates.{0} 2 (aWeil A.val y).val)

/-- Packet trace equality at all translates without a matching assertion there. -/
def BinaryTraces : Prop :=
  let B := L.table none
  let x := (binaryIndex F).key ψ
  let H := B.group x
  ∃ (D : BinaryCoordinate F H) (A : ARep nonarchimedean (localWeilGroup F) 2),
    aClassOf A = ψ.val ∧ ∀ J : OpenSubgroup H.X, ∃ (K : OpenSubgroup H.X)
      (hk : IsCompact (K : Set H.X)) (hle : K ≤ H.identity), K ≤ J ∧
        ∀ w, ∑ j : (B.packet x).Occ, H.theta ((B.packet x).label j)
            (H.torusTest K hk hle (D.identify (D.chart (reciprocityHom F e w)))).val =
          LinearMap.trace ℂ _ (wdCoordinates.{0} 2 (aWeil A.val w).val)

end LocalSystem

/-- Recover the packet traces, weights and tempered tests from eventual comparisons. -/
def BinaryRayStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F)) (e : ReciprocityCandidate F)
    (ψ : (binaryIndex F).Param),
    let x := (binaryIndex F).key ψ
    let H := (L.table none).group x
    (L.BinaryTransfer F e ψ → L.BinaryRay F e ψ) ∧
    (∀ D : IndexTwo H.identity.toSubgroup, (∀ t, D.conjugation t = t⁻¹) →
      (L.transfer none).ECR1 x → L.BinaryRay F e ψ → L.BinaryTraces F e ψ ∧
        L.BinaryLines F e ψ ∧ L.TemperedTests (binaryIndex F) ψ)

end Langlands.Endoscopy.Classification
