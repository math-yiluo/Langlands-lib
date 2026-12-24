import Langlands.Endoscopy.Tempered.GeneratorAction
import Langlands.Endoscopy.Tempered.IsolatedCounts
import Langlands.Endoscopy.Classification.NormalizerGroup

/-! # Generator tests in the intertwining relation -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

namespace PacketTable
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

namespace Presentation
variable (p : B.Presentation x)

/-- Only a residual letter, with no flip or block permutation. -/
def residualLetter (s : A (B.P p.residual).I) : p.Word := ⟨1,s⟩

/-- A reflection at one good general linear block. -/
def reflectionLetter (j : {j // B.C.goodType (B.P x).group (p.gl j)}) : p.Word :=
  ⟨(p.reflGen j.val).2,0⟩

/-- Include the identity, the residual generators and one reflection per
inserted good pair. -/
def TestLetter (w : p.Word) : Prop :=
  w = p.residualLetter 0 ∨ (∃ j, w = p.residualLetter (e j)) ∨ ∃ j, w = p.reflectionLetter j

theorem residualLetter_component (s : A (B.P p.residual).I) :
    p.component (p.residualLetter s) = BlockProjection.pad p.keep s := by
  simp [component, residualLetter]

theorem reflectionLetter_component (j : {j // B.C.goodType (B.P x).group (p.gl j)}) :
    p.component (p.reflectionLetter j) = e (p.places (.inr (j,false))) := by
  simp only [component, reflectionLetter, reflGen, map_zero, zero_add]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    have : k.val ≠ j.val := fun eq => hk (Subtype.ext eq)
    simp [this]
  · simp

theorem TestLetter.basic {p : B.Presentation x} {w : p.Word} (h : p.TestLetter w) :
    w.perm = 1 ∧ (p.component w = 0 ∨ ∃ j, p.component w = e j) := by
  rcases h with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact ⟨rfl,Or.inl (by rw [residualLetter_component,map_zero])⟩
  · exact ⟨rfl,Or.inr ⟨p.keep j, by rw [residualLetter_component,BlockProjection.pad_e]⟩⟩
  · exact ⟨rfl,Or.inr ⟨_,p.reflectionLetter_component j⟩⟩

/-- A reflection tests both copies, even before imposing any condition on
the determinant of the central vector. -/
theorem testLetter_covers (s : A (B.P x).I) (hs : s = 0 ∨ ∃ j, s = e j) :
    ∃ w : p.Word, p.TestLetter w ∧ (B.P x).family.det (p.component w) = (B.P x).family.det s ∧
      (B.P x).family.centralRelations.mkQ (p.component w) = (B.P x).family.centralRelations.mkQ s := by
  rcases hs with rfl | ⟨k,rfl⟩
  · refine ⟨p.residualLetter 0,Or.inl rfl,?_⟩
    rw [residualLetter_component,map_zero]
    exact ⟨rfl,rfl⟩
  obtain ⟨j,rfl⟩ := p.places.surjective k
  rcases j with j | ⟨j,b⟩
  · refine ⟨p.residualLetter (e j),Or.inr (Or.inl ⟨j,rfl⟩),?_⟩
    rw [residualLetter_component,BlockProjection.pad_e]
    exact ⟨rfl,rfl⟩
  · refine ⟨p.reflectionLetter j,Or.inr (Or.inr ⟨j,rfl⟩),?_⟩
    rw [reflectionLetter_component]
    refine ⟨?_,p.gen_place (j := j) (k := j) rfl false b⟩
    simp [GoodFamily.det,dimParity,e,ECR.Parameter.family,p.inserts]

end Presentation

namespace Transfers.Operators
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} (R : D.Operators) (p : B.Presentation x)

/-- A finite set of words, each tested on its complementary component. -/
def GeneratorTests : Prop :=
  ∀ w : p.Word, p.TestLetter w → ∀ f, B.S.OnComponent ((B.P x).family.det (p.component w) + 1) f →
    R.value p w f = 0

theorem generatorTests_iff (h : R.ALIR x) :
    R.GeneratorTests p ↔ ECR.Spectrum.GeneratorVanish (B.packet x) := by
  constructor
  · intro tests s hs f hf
    obtain ⟨w,hw,det,eq⟩ := p.testLetter_covers s hs
    have vanish := (h.2 p w f).1.trans (tests w hw f (by rw [det]; exact hf))
    unfold ECR.Spectrum.distribution at vanish ⊢
    simpa only [map_add,eq] using vanish
  · intro vanish w hw f hf
    exact (h.2 p w f).1.symm.trans (vanish _ hw.basic.2 f hf)

end Transfers.Operators

/-- Alternatively test the unnormalized isolation data, before transferring
the occurrence labels to the local packet. -/
def Provisional.GeneratorTests (Z : B.Provisional x) : Prop :=
  ∀ s : A (B.P x).I, (s = 0 ∨ ∃ j, s = e j) → ∀ f, B.S.OnComponent ((B.P x).family.det s + 1) f →
    Z.value ((B.P x).family.centralRelations.mkQ s) f = 0

theorem Provisional.generatorVanish {Z : B.Provisional x} {E : Z.Isolation} (ha : E.Assigned)
    (tests : Z.GeneratorTests) : ECR.Spectrum.GeneratorVanish (B.packet x) := by
  intro s hs f hf
  have twice : (B.P x).sArthur + (B.P x).sArthur = 0 := by
    funext j
    exact CharTwo.add_self_eq_zero _
  rw [E.assigned_distribution ha, Provisional.normalized, add_assoc, twice, add_zero,
    tests s hs f hf, mul_zero]

end PacketTable

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) {G : Index (Quadratic W)} {C : Comparisons W}

/-- Only tests at one presentation or one assigned isolation per even
orthogonal key are needed through the specified degree. -/
def TemperedGeneratorTests (G : Index (Quadratic W)) : Prop :=
  ∀ K (x : Key K), x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
    let B := L.table K
    let R := L.ops K
    B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular ∧
    (x.G.degree = 0 → ∀ z, z ∈ (B.group x).identity) ∧
    ((∃ p : B.Presentation x, R.GeneratorTests p) ∨
      ∃ (Z : B.Provisional x) (E : Z.Isolation), E.Assigned ∧ Z.GeneratorTests)

/-- The determinant actions for the tempered keys used at the co-tempered
step. No unitarity or final comparison at this degree is used. -/
theorem temperedActions (below : (L.componentClaims C).Below G) (early : L.ComponentEarly C G)
    (tests : L.TemperedGeneratorTests G) (K : Option (Quadratic W)) (x : Key K)
    (le : x.G.degree ≤ G.degree) (ht : x.G.Tempered x.ψ) : (L.table K).EvenAction x := by
  obtain ⟨H,rfl,φ⟩ := x
  have stage : (L.componentClaims C).TemperedStage H := by
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · exact (below H lt).2.1
    · have small : (L.componentClaims C).Below H := fun J hj => below J (Nat.lt_of_lt_of_eq hj eq)
      exact early.tempered H eq small (early.restricted H eq small)
  obtain ⟨⟨_,alir⟩,free,_⟩ := stage φ ht
  have h := tests _ (H.key φ) le ht
  apply (PacketTable.evenAction_iff_generators (B := L.table H.extension) (x := H.key φ)
    free (fun he => (h he).1) (fun he => (h he).2.1)).mpr
  intro he
  rcases (h he).2.2 with ⟨p,hp⟩ | ⟨Z,E,ha,hz⟩
  · exact ((L.ops H.extension).generatorTests_iff p alir).mp hp
  · exact PacketTable.Provisional.generatorVanish ha hz

end LocalSystem
end Langlands.Endoscopy.Classification
