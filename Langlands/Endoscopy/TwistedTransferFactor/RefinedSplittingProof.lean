import Langlands.Endoscopy.TwistedTransferFactor.RefinedSplitting
import Langlands.Endoscopy.TwistedTransferFactor.SplittingCompositionProof
import Langlands.Endoscopy.TwistedTransferFactor.SplittingDecompositionProof
import Langlands.Endoscopy.TwistedTransferFactor.FixedCocycleProof

/-! # Construction and frame independence of the refined splitting class -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor LocalDuality FixedTorus

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace SplittingFrame

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {S T : CommGroupScheme (Spec (CommRingCat.of F))}
  {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
  {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
  {X Y : SplittingFrame B θ i a} {z z' : Cycle K T}

private local instance : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

private def path (X Y : SplittingFrame B θ i a) (σ : K ≃ₐ[F] K) : SplittingPath X Y σ :=
  Classical.choice (((splittingDecomposition X Y).1 σ).1)

private theorem diagonal (hB : B.GaloisEquivariant) (X : SplittingFrame B θ i a) :
    ∃! z, X.IsDiagonal z := by
  let f (σ : K ≃ₐ[F] K) := (path X X σ).value
  have hf (σ τ) : f (σ * τ) = f σ * σ • f τ :=
    (splittingComposition (path X X σ) (path X X τ) (path X X (σ * τ))).2 hB
  refine ⟨⟨f, hf⟩, fun σ P => ?_, fun z hz => Subtype.ext (funext fun σ => hz σ (path X X σ))⟩
  exact congrArg SplittingPath.value ((((splittingDecomposition X X).1 σ).2).elim _ _)

private theorem ordinary (hz : X.IsDiagonal z) : IsSplittingCocycle d i a z := by
  have : IsSepClosed K := ‹IsSepClosure F K›.sep_closed
  have : Infinite K := infinite_of_isSepClosed K
  refine ⟨X.h, X.e, X.conjugates, fun σ => ?_⟩
  let P := path X X σ
  refine ⟨P.w, (B.n P.w).val, P.t,
    (titsAction d.toSplitPinning B.n B.canonical).2.2.1 B.simple P.w, P.coset, ?_⟩
  rw [← (splittingFormula P).2.2.2 P]
  exact ((splittingPath P).2.2.2.2 _).mpr (hz σ P)

private theorem boundary (hB : B.GaloisEquivariant) (hz : X.IsDiagonal z)
    (hz' : Y.IsDiagonal z') : FixedBoundary θ z z' := by
  let P := path X Y 1
  refine ⟨P.value, (splittingPath P).2.2.2.1, fun σ => ?_⟩
  have left := (splittingComposition P (path Y Y σ) (path X Y (1 * σ))).2 hB
  have right := (splittingComposition (path X X σ) P (path X Y (σ * 1))).2 hB
  rw [one_mul, one_smul, ← hz' σ] at left
  rw [mul_one, ← hz σ] at right
  rw [mul_assoc, ← right, left, inv_mul_cancel_left]

private theorem properties (hz : X.IsDiagonal z) : IsLocallyConstant z.val ∧
    IsSplittingCocycle d i a z ∧ (∀ σ, onPoints K θ.hom (z.val σ) = z.val σ) := by
  refine ⟨?_, ordinary hz, fun σ => ?_⟩
  · rw [show z.val = fun σ => (path X X σ).value from funext (fun σ => hz σ _)]
    exact ((splittingDecomposition X X).2 (path X X)).2
  · rw [hz σ (path X X σ)]
    exact (splittingPath (path X X σ)).2.2.2.1

private theorem lift_exists (hB : B.GaloisEquivariant) (X : SplittingFrame B θ i a)
    {j : S ⟶ T} (m : Model K θ j) : ∃ c, X.IsRefinement j c := by
  obtain ⟨z, hz, _⟩ := diagonal hB X
  obtain ⟨hl, _, hf⟩ := properties hz
  obtain ⟨w, hw, _⟩ := (fixedCocycle m z hl).1.mp hf
  obtain ⟨hc, _⟩ := (fixedCocycle m z hl).2 w hw
  exact ⟨lcClass w hc, z, w, hc, hz, hw, rfl⟩

private theorem compare (hB : B.GaloisEquivariant) {j : S ⟶ T} (m : Model K θ j)
    {c c' : TorusH1 F K S} (hc : X.IsRefinement j c) (hc' : Y.IsRefinement j c') : c = c' := by
  obtain ⟨z, w, _, hz, hw, rfl⟩ := hc
  obtain ⟨z', w', hl', hz', hw', rfl⟩ := hc'
  obtain ⟨_, _, he⟩ := (fixedCocycle m z (properties hz).1).2 w hw
  exact (he z' w' hw' hl').mpr (boundary hB hz hz')

end SplittingFrame

open SplittingFrame

theorem refinedSplitting : RefinedSplittingStatement.{u} := by
  intro F K _ _ _ _ G _ _ T d α B θ i a hB X
  refine ⟨diagonal hB X, fun z hz => ?_, ?_⟩
  · obtain ⟨hl, ho, hf⟩ := properties hz
    exact ⟨hl, ho, hf, fun _ _ hz' => boundary hB hz hz'⟩
  intro S j m
  obtain ⟨c, hc⟩ := lift_exists hB X m
  refine ⟨⟨c, hc, fun _ hc' => SplittingFrame.compare hB m hc' hc⟩, fun b hb => ⟨?_, ?_⟩⟩
  · obtain ⟨z, w, _, hz, hw, rfl⟩ := hb
    obtain ⟨hl, ho, _⟩ := properties hz
    obtain ⟨_, he, _⟩ := (fixedCocycle m z hl).2 w hw
    exact ⟨z, hl, ho, he.symm⟩
  · intro Y
    obtain ⟨b', hb'⟩ := lift_exists hB Y m
    exact (SplittingFrame.compare hB m hb' hb) ▸ hb'

end Langlands.Endoscopy.TwistedTransferFactor
