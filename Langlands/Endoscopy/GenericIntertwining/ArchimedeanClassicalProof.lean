import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanScalarProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalPinnedProof

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open VirtualRepresentation LiftScalar ClassicalTits ClassicalWeight ClassicalFold
open ClassicalPinned ArchimedeanLift
open scoped Classical

namespace ArchimedeanClassical

private theorem component_apply (g : RealWeil) :
    component g = if g.parity then -1 else 1 := rfl

private theorem component_sq : component ^ 2 = 1 := by
  ext g
  simp [pow_two, component_apply]
  split <;> simp

private theorem class_trivial {G : Type} [Group G] [TopologicalSpace G]
    (V : ArchimedeanLift.Continuous G) (B : Module.Basis Unit ℂ V.val)
    (h : ∀ g j, V.val.representation g (B j) = B j) :
    ofRep V = ExactGrothendieckGroup.characterClass (1 : G →ₜ* ℂˣ) := by
  have h' := SignedOrbit.class_of_eigenbasis V.property B (fun _ => (1 : G →ₜ* ℂˣ))
    (by intro g j; simp [h])
  simp only [Fintype.sum_unique] at h'
  exact h'

private theorem real_trivial : ofRep RealCharacterData.trivial.representation =
    ExactGrothendieckGroup.characterClass (1 : RealWeil →ₜ* ℂˣ) := by
  apply class_trivial _ (Module.Basis.singleton Unit ℂ)
  intro g j
  exact (realCharacter_apply 1 g _).trans (one_mul (_ : ℂ))

private theorem complex_trivial : ofRep ComplexCharacterData.trivial.representation =
    ExactGrothendieckGroup.characterClass (1 : ComplexWeil →ₜ* ℂˣ) := by
  apply class_trivial _ (Module.Basis.singleton Unit ℂ)
  intro g j
  exact (complexCharacter_apply 1 g _).trans (one_mul (_ : ℂ))

/-- The induction of the trivial complex character splits into the two
characters of the component group in the exact continuous group. -/
theorem induced_trivial : ofRep ComplexCharacterData.trivial.realInducedRepresentation =
    Shape.pinned component .pair := by
  let v : Fin 2 → ℂ × ℂ := ![(1, 1), (1, -1)]
  have hs : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rintro ⟨x,y⟩ _
    let S := Submodule.span ℂ (Set.range v)
    have hv (i : Fin 2) : v i ∈ S := Submodule.subset_span (Set.mem_range_self _)
    have h := S.add_mem (S.smul_mem ((x + y)/2) (hv 0)) (S.smul_mem ((x - y)/2) (hv 1))
    have he : ((x + y)/2) • v 0 + ((x - y)/2) • v 1 = (x,y) := by
      ext <;> simp [v] <;> ring
    rwa [he] at h
  let B := basisOfTopLeSpanOfCardEqFinrank v hs (by simp [Module.finrank_prod])
  have hB : ⇑B = v := coe_basisOfTopLeSpanOfCardEqFinrank ..
  let χ : Fin 2 → RealWeil →ₜ* ℂˣ := ![1,component]
  let V := ComplexCharacterData.trivial.realInducedRepresentation
  have ha (g : RealWeil) (j : Fin 2) : V.val.representation g (B j) = (χ j g : ℂ) • B j := by
    change twoDimensionalAction 1 g (B j) = (χ j g : ℂ) • B j
    rw [twoDimensionalAction_apply, hB]
    fin_cases j <;> cases he : g.parity <;> ext <;> simp [χ, v, component_apply, he]
  have h := SignedOrbit.class_of_eigenbasis V.property B χ ha
  rw [Fin.sum_univ_two] at h
  exact h

private theorem real_pinned (z : Shape) (t : ℝˣ) (r : NNReal) (hr : 0 < r) :
    ((realRoot z).rank t r hr).pinned = z.pinned component := by
  cases z with
  | split => exact real_trivial
  | pair => exact induced_trivial
  | unitary =>
    simp only [realRoot, RealRoot.rank, RankOne.pinned, real_trivial, induced_trivial, Shape.pinned]
    abel

variable {k : Kind} {n : ℕ} {L M N : Levi k n} {a b : Signed n}
  {P : Path (Weight n)} {x : L.splitCenter} {c : Weight n → L.splitCenter}

private theorem shape_split (hL : L.Standard) (hs : ∀ α, L.galois.act α = α)
    {z : Lattice n} (hz : z ∈ labels L) : shape L z = .split := by
  rcases (classicalOrbitFibre k n L hL (.inl hs) z hz).2 with ⟨hu, hp, _⟩ | ⟨α, _, hn, _⟩
  · simp [shape, hz, hp, hu]
  · exact (hn (hs α)).elim

/-- Read the absolute coroot fibres of a classical path in the lattice
of the diagonal torus, with the split centre embedded by inclusion. -/
def Parameter.action {G : Type} [Group G] [TopologicalSpace G] {w : G} {η : G →ₜ* ℂˣ}
    (J : Parameter w η L P) (hP : ClassicalWeight.Realizes L M N a b P x c)
    (R : Path (Lattice n)) : ArchimedeanLift.Action (Weight n) (Lattice n) (Lattice n)
      L.splitCenter w where
  dual := P
  reduced := R
  V := J.V
  opposite := J.opposite
  embed := L.splitCenter.subtype
  inj := Subtype.val_injective
  x := x
  coroots := returning k a b
  lift := hP.defect_eq
  restrict := restrict L
  maps := by
    intro α hα
    rw [← hP.image]
    exact Finset.mem_image_of_mem _ hα
  weight := c
  weights := hP.weight
  torus := J.torus
  pinned := J.pinned
  levi := by
    intro β hβ
    rw [hP.full β hβ]
    exact J.levi β hβ

end ArchimedeanClassical

open ArchimedeanClassical

theorem archimedeanClassical : ArchimedeanClassicalStatement := by
  intro k n L M N hL a b P x c A R hP hR
  constructor
  · intro hs J H
    obtain ⟨piece, hrow, hcol, _⟩ := classicalPinned (1 : ComplexWeil →ₜ* ℂˣ)
      (by ext g; simp [pow_two])
      L M N hL (.inl hs) a b P x c A R hP hR (fun β => (J.pinned β).val)
      (fun β => (J.pinned β).property) J.basis
    have href : (J.action hP R).Refines (fun _ => complexRank) := by
      refine ⟨piece, hrow, ?_⟩
      intro z hz
      have hl : z ∈ labels L := by
        rw [← hR.rel₁]
        exact (Finset.mem_filter.mp hz).2.1
      have hc := hcol z hz
      rw [shape_split hL hs hl] at hc
      exact complex_trivial.trans hc
    exact archimedeanScalar.1 (J.action hP R) H href
  · intro hf J H
    obtain ⟨piece, hrow, hcol, heven⟩ := classicalPinned component component_sq
      L M N hL hf a b P x c A R hP hR (fun β => (J.pinned β).val)
      (fun β => (J.pinned β).property) J.basis
    have href : (J.action hP R).Refines (fun z => (realRoot (shape L z)).rank 1 1 one_pos) := by
      exact ⟨piece, hrow, fun z hz => (real_pinned _ 1 1 one_pos).trans (hcol z hz)⟩
    exact archimedeanScalar.2 (J.action hP R) H (fun z => realRoot (shape L z))
      (fun z hz => congrArg realRoot (heven z hz)) href

end Langlands.Endoscopy.GenericIntertwining
