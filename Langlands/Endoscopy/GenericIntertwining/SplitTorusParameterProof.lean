import Langlands.Endoscopy.GenericIntertwining.SplitTorusParameter
import Langlands.Endoscopy.GenericIntertwining.ClassicalCentralBlocksProof
import Langlands.Weil.Representation.CharacterLineDual
import Langlands.WeilDeligne.TensorDual

/-! # The p-adic parameter of a full split central lattice

This file proves `SplitTorusParameterStatement`. The weight pairs are the
character lines of the reciprocity pullbacks of the inducing character, and the
split central action is evaluation of that character at the unit `-1`. -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureWeilDeligne
open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned Aubert.General
open scoped Classical

universe u v l g d

namespace SplitTorus

variable {k : Kind} {n : ℕ} {L M N : Levi k n} {a b : Signed n}
  {P : Path (Weight n)} {x : L.splitCenter} {c : Weight n → L.splitCenter}
  {K : Type l} [Field K] {G : Type g} [Group G] [TopologicalSpace G]
  {U : Frame k n K G} {D : Parabolic G}

/-- Evaluation of any character at a fixed field unit, as a character
on the lattice of split central cocharacters. -/
def value {B : Type u} [Field B] [Algebra B K] (h : U.Realizes L D B)
    (χ : D.M →ₜ* ℂˣ) (t : Bˣ) : L.splitCenter →+ Additive ℂˣ :=
  AddMonoidHom.mk' (fun y => Additive.ofMul (χ (Frame.eval h y t))) (by
    intro y z
    rw [CentralBlocks.eval_add, map_mul]
    rfl)

theorem coordinates_restrict (full : ∀ α : Lattice n, α ∈ L.splitCenter) (α : Lattice n) :
    coordinates (restrict L α) = α := by
  ext i
  simp [coordinates, restrict, full, axis, dotProduct_single]

theorem lines_eq_singleton (full : ∀ α : Lattice n, α ∈ L.splitCenter)
    (hP : ClassicalWeight.Realizes L M N a b P x c) {β : Weight n} (hβ : β ∈ P.returning) :
    lines L β = {coordinates β} := by
  rw [← hP.image] at hβ
  obtain ⟨α,hα,rfl⟩ := Finset.mem_image.mp hβ
  rw [coordinates_restrict full]
  ext γ
  rw [lines, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_,h⟩
    exact Function.LeftInverse.injective (coordinates_restrict full) h
  · rintro rfl
    exact ⟨(Finset.mem_filter.mp hα).1, rfl⟩

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

private theorem pair_dual (ρ : weilSubgroup F E →ₜ* ℂˣ) :
    Nonempty (WeilDeligneRepresentation.Equiv (characterPair.{u,v} F E ρ).dual
      (characterPair.{u,v} F E ρ⁻¹)) := by
  refine ⟨(WeilDeligneRepresentation.dualZeroMonodromyEquiv _).trans ?_⟩
  exact ⟨FiniteRepresentation.dualCharacterLineEquiv ρ.toMonoidHom, by
    change _ ∘ₗ (0 : Module.End ℂ _) = (0 : Module.End ℂ _) ∘ₗ _
    simp⟩

private theorem pinned_basis (full : ∀ α : Lattice n, α ∈ L.splitCenter)
    (β : Weight n) (hβ : lines L β = {coordinates β}) :
    RootBasis L (1 : weilSubgroup F E →ₜ* ℂˣ) β
      (characterPair.{u,v} F E 1).toFiniteRepresentation := by
  have hs : ∀ α, L.galois.act α = α := fun α => (full α).1
  have hu : ¬ OddUnitary L := by
    rintro ⟨_,hn,hg⟩
    let i : Fin n := ⟨0, by omega⟩
    have hh := hg (fun _ => 1) i
    rw [hs] at hh
    norm_num at hh
  let _ : Unique ↥(lines L β) := by
    rw [hβ]
    exact ⟨⟨⟨_, Finset.mem_singleton_self _⟩⟩, fun j => Subtype.ext (Finset.mem_singleton.mp j.2)⟩
  let B := (Module.Basis.singleton ↥(lines L β) ℂ).map
    (ULift.moduleEquiv : ULift.{max u v} ℂ ≃ₗ[ℂ] ℂ).symm
  refine ⟨id, B, fun _ => 1, fun j => (hs j.val).symm, by simp, by simp [hu], ?_⟩
  intro w j
  change (1 : ℂ) • B j = if (1 : ℂˣ) = 1 then B j else _
  simp

private theorem levi_line (ρ : weilSubgroup F E →ₜ* ℂˣ) (w : weilSubgroup F E)
    (t : Lattice n →+ Additive ℂˣ) (α : Lattice n) (ht : ρ w = (t α).toMul) :
    PadicLift.LeviPart w (characterPair.{u,v} F E ρ)
      (characterPair.{u,v} F E 1).toFiniteRepresentation t {α} := by
  let s : Finset (Lattice n) := {α}
  let f : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have hs : s.card = 1 := Finset.card_singleton α
  let _ : Unique (Fin s.card) := by rw [hs]; infer_instance
  let B := (Module.Basis.singleton (Fin s.card) ℂ).map
    (ULift.moduleEquiv : ULift.{max u v} ℂ ≃ₗ[ℂ] ℂ).symm
  let m : Module.End ℂ (ULift.{max u v} ℂ) := (ρ w : ℂ) • 1
  refine ⟨LinearEquiv.refl ℂ _, m, ?_, f, B, ?_, ?_⟩
  · ext z
    change (ρ w : ℂ) • z = (ρ w : ℂ) • ((1 : ℂ) • z)
    rw [one_smul]
  · intro i j hij
    exact (ne_of_lt hij (Subsingleton.elim _ _)).elim
  · intro i
    have hi : (f i).val = α := Finset.mem_singleton.mp (f i).property
    change LinearMap.toMatrix B B m i i = ((t (f i).val).toMul : ℂ)
    rw [LinearMap.toMatrix_apply, hi]
    change B.repr ((ρ w : ℂ) • B i) i = _
    simp [ht]

variable [Algebra E.field K]

private theorem pullback_neg (e : ReciprocityFamily F) (h : U.Realizes L D E.field)
    (hc : ContinuousEval h) (χ : D.M →ₜ* ℂˣ) (y : L.splitCenter) :
    pullback e h hc χ (-y) = (pullback e h hc χ y)⁻¹ := by
  ext w
  exact congrArg (fun z : Additive ℂˣ => (z.toMul : ℂ))
    (map_neg (value h χ (reciprocityUnits F e E w)) y)

end SplitTorus

open SplitTorus

theorem splitTorusParameter : SplitTorusParameterStatement.{u,v,l,g,d} := by
  intro p _ F e E ψ w hw k n L M N full a b P x c hP K _ _ G _ _ U D h hc χ
  let lift : Lattice n →+ L.splitCenter := AddMonoidHom.mk' (fun α => ⟨α, full α⟩) (by
    intro α δ
    rfl)
  let t := (value h χ (-1)).comp lift
  let ρ (β : Weight n) := pullback e h hc χ (lift (coordinates β))
  have hs : ∀ β ∈ P.returning, lines L β = {coordinates β} :=
    fun _ hβ => lines_eq_singleton full hP hβ
  let J : PadicClassical.Parameter.{u,v} ψ w L P := {
    splitting := .split
    split := fun _ α => (full α).1
    pair := fun β => characterPair F E (ρ β)
    cont := fun β => characterPair_isContinuous F E (ρ β)
    opposite := by
      intro β _
      have hn : ρ (-β) = (ρ β)⁻¹ := pullback_neg e h hc χ (lift (coordinates β))
      rw [hn]
      exact pair_dual _
    torus := t
    pinned := fun _ => (characterPair.{u,v} F E 1).toFiniteRepresentation
    continuous := fun _ => characterPair_isContinuous F E 1
    basis := fun β hβ => pinned_basis full β (hs β hβ)
    levi := by
      intro β hβ
      rw [hs β hβ]
      apply levi_line
      change χ (Frame.eval h (lift (coordinates β)) (reciprocityUnits F e E w)) = _
      rw [hw]
      rfl }
  refine ⟨J, rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  intro V _ _ π hπ y v
  exact hπ _ v

end Langlands.Endoscopy.GenericIntertwining
