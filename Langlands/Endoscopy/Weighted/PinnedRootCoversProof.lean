import Langlands.Endoscopy.Weighted.PinnedRootCovers

/-! # The two pinned covers at a common parameter: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory Nonstandard LocalDuality

universe u

namespace PinnedRootCoversProof

/-- A star action preserves the set of simple roots. -/
theorem image_simple {Γ : Type} [Group Γ] {M : BasedDatum.{0,0,0}} (ρ : StarAction Γ M)
    (γ : Γ) : (ρ γ).val.indexEquiv '' M.simple = M.simple := by
  have h : ∀ i, i ∈ M.base.support ↔ (ρ γ).val.indexEquiv i ∈ M.base.support := (ρ γ).property
  ext i
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (h j).mp hj
  · intro hi
    refine ⟨(ρ γ).val.indexEquiv.symm i, (h _).mpr ?_, Equiv.apply_symm_apply _ _⟩
    rw [Equiv.apply_symm_apply]
    exact hi

section Pinnings

variable {k Γ : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ] {π : UnramifiedQuotient k Γ}

/-- The coroot equation of a derived cover in two unramified pinnings. -/
theorem isCover_coroot {A M : BasedDatum.{0,0,0}} {α : StarAction Γ A} {μ : StarAction Γ M}
    {a : UnramifiedPinning π A α} {m : UnramifiedPinning π M μ}
    {f : a.pinned.group ⟶ m.pinned.group} {e : A.Y →ₗ[ℤ] M.Y} {j : A.I ≃ M.I}
    (h : a.IsCover m f e j) (i : A.I) : e (A.datum.coroot i) = M.datum.coroot (j i) := by
  cases a with
  | ofPin d ρ hd =>
    cases m with
    | ofPin g ν hg => exact h.coroots i

/-- The covering cocharacter map intertwines the two star actions of the
finite quotient. -/
theorem isCover_star {A M : BasedDatum.{0,0,0}} {α : StarAction Γ A} {μ : StarAction Γ M}
    {a : UnramifiedPinning π A α} {m : UnramifiedPinning π M μ}
    {f : a.pinned.group ⟶ m.pinned.group} {e : A.Y →ₗ[ℤ] M.Y} {j : A.I ≃ M.I}
    (h : a.IsCover m f e j) (γ : Γ) (y : A.Y) :
    e ((α γ).val.coweightEquiv.symm y) = (μ γ).val.coweightEquiv.symm (e y) := by
  cases a with
  | ofPin d ρ hd =>
    cases m with
    | ofPin g ν hg =>
      obtain ⟨σ, rfl⟩ := π.surj γ
      have h₁ : ρ (π.proj σ) = pinningStar d.pin σ := DFunLike.congr_fun hd σ
      have h₂ : ν (π.proj σ) = pinningStar g.pin σ := DFunLike.congr_fun hg σ
      rw [h₁, h₂]
      exact h.star σ y

/-- The diagram data on five unramified pinnings, with the transport given
through the finite quotient, realized directly in the pinned groups. -/
theorem lieDiagram_of_pinnings {M A H Z G D E : BasedDatum.{0,0,0}}
    {μ : StarAction Γ M} {α : StarAction Γ A} {η : StarAction Γ H} {ζ : StarAction Γ Z}
    {κ : StarAction Γ G}
    (m : UnramifiedPinning π M μ) (a : UnramifiedPinning π A α) (h : UnramifiedPinning π H η)
    (b : UnramifiedPinning π Z ζ) (g : UnramifiedPinning π G κ)
    (T : DiagramTorusMaps D M E A Z) (P : DiagramRootTable T) (C : DiagramAmbient P H G)
    (f₁ : a.pinned.group ⟶ m.pinned.group) (f₂ : b.pinned.group ⟶ h.pinned.group)
    (c₁ : a.IsCover m f₁ T.e₁.toIntLinearMap C.firstIndex)
    (c₂ : b.IsCover h f₂ (C.h.symm.toLinearMap.comp T.e₂.toIntLinearMap) C.secondIndex)
    (s₁ : DiagramSemisimple A) (s₂ : DiagramSemisimple Z)
    (tr : ∀ σ : Gal(SeparableClosure k/k), Nonempty (DiagramTransport C
      (α (π.proj σ)).val (ζ (π.proj σ)).val (μ (π.proj σ)).val (η (π.proj σ)).val
      (κ (π.proj σ)).val)) :
    ∃ L : DiagramLieData m.pinned a.pinned h.pinned b.pinned g.pinned,
      L.D = D ∧ L.E = E ∧ HEq L.T T ∧ HEq L.P P ∧ HEq L.C C ∧
      L.firstMap = f₁ ∧ L.secondMap = f₂ := by
  cases m with
  | ofPin m₀ ρm hm =>
  cases a with
  | ofPin a₀ ρa ha =>
  cases h with
  | ofPin h₀ ρh hh =>
  cases b with
  | ofPin b₀ ρb hb =>
  cases g with
  | ofPin g₀ ρg hg =>
  dsimp only [UnramifiedPinning.pinned] at f₁ f₂ ⊢
  refine ⟨⟨D, E, T, P, C, f₁, f₂, c₁, c₂, s₁, s₂, fun σ => ?_⟩,
    rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩
  have em : ρm (π.proj σ) = pinningStar m₀.pin σ := DFunLike.congr_fun hm σ
  have ea : ρa (π.proj σ) = pinningStar a₀.pin σ := DFunLike.congr_fun ha σ
  have eh : ρh (π.proj σ) = pinningStar h₀.pin σ := DFunLike.congr_fun hh σ
  have eb : ρb (π.proj σ) = pinningStar b₀.pin σ := DFunLike.congr_fun hb σ
  have eg : ρg (π.proj σ) = pinningStar g₀.pin σ := DFunLike.congr_fun hg σ
  have t := tr σ
  rw [em, ea, eh, eb, eg] at t
  exact t

end Pinnings

section Family

variable {k Γ : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ]
  {D K B : BasedDatum.{0,0,0}}
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : EllipticRootBase D K B Γ E} {F : EllipticRootFamily S} {π : UnramifiedQuotient k Γ}
  {p : F.Pinnings π} {x : F.diagram.Common}

/-- The finite-quotient compatibilities of the selected pair of covers. -/
theorem compatible (Q : p.CoverAt x) : Q.Compatible where
  projection := by
    ext y
    rw [← Q.C.lift y, Q.ambient, Q.sc]
    rfl
  coroot₁ := isCover_coroot Q.firstCover
  coroot₂ := isCover_coroot Q.secondCover
  based₁ := image_simple Q.first
  based₂ := image_simple Q.second
  transport γ := by
    obtain ⟨σ, rfl⟩ := π.surj γ
    exact Q.transport σ
  star₁ := isCover_star Q.firstCover
  star₂ := isCover_star Q.secondCover

/-- The selected pair of covers gives a diagram on the actual pinned groups. -/
theorem lieDiagram (Q : p.CoverAt x) : Q.LieDiagram :=
  lieDiagram_of_pinnings (p.left x) Q.a (p.right x) Q.b p.G Q.T Q.table Q.C Q.firstMap
    Q.secondMap Q.firstCover Q.secondCover Q.semisimple₁ Q.semisimple₂ Q.transport

end Family

end PinnedRootCoversProof

open PinnedRootCoversProof in
/-- Both conclusions of `PinnedRootCoversStatement`. -/
theorem pinnedRootCovers (k Γ : Type) [Field k] [CharZero k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Group Γ] [Finite Γ]
    (D K B : BasedDatum.{0,0,0}) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : PinnedRootCoversStatement k Γ D K B E :=
  fun _ _ _ _ _ Q => ⟨compatible Q, lieDiagram Q⟩

end Langlands.Endoscopy.Weighted
