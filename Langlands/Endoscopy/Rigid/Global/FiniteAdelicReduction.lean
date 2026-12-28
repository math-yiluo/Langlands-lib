import Langlands.Endoscopy.Rigid.Global.AdelicLevelDetection
import Langlands.Endoscopy.Rigid.Global.FiniteLocalComparisonStatement
import Langlands.Endoscopy.Rigid.Global.FiniteAdelicComparisonStatement

/-! # From finite local comparison to finite adelic comparison

Specialization of the principal image and of the adelic Shapiro cocycle
at a finite index, as in the proof of Kaletha, Proposition 3.5.2.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois Resolution GeometricAdeles AdelicShapiro
open scoped TensorProduct

universe u

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F} {v : Place F}

local notation "D" => Gal(AlgebraicClosure (Completion v)/Completion v)
local notation "L" => AlgebraicClosure (Completion v)
local notation "K" => AlgebraicClosure F

namespace AdelicLevel

variable (ι i v) in
/-- Transport a geometric point to the completion and include it in the first torus. -/
def localEmbed : LevelPoints ι i K →* TPoints ι i L :=
  (embed ι i L).comp (LevelPoints.extendEquiv ι i v).toMonoidHom

theorem localEmbed_smul (σ : D) (p : LevelPoints ι i K) :
    localEmbed ι i v (decomp ι v σ • p) = σ • localEmbed ι i v p := local_embed_smul σ p

theorem specialize_component (p : LevelPoints ι i K) :
    Points.specialize ι v (component ι i p) = localEmbed ι i v p := by
  apply Points.ext
  intro y
  apply Units.ext
  change evaluate ι v 1 ((p.eval (present ι i y)).val ⊗ₜ[F] (1 : Langlands.Global.Adeles F)) = _
  rw [evaluate_tmul, map_one, map_one, mul_one]
  rfl

theorem localA_ofGlobal (c : LevelCocycle ι i) (σ τ : D) :
    (ofGlobal c).localA v σ τ = localEmbed ι i v (c.val (decomp ι v σ, decomp ι v τ)) :=
  specialize_component _

theorem localA_ofShapiro (s : Sections ι) (x : Cocycles F) (σ τ : D) :
    (ofBand (cocycle s x) i).localA v σ τ =
      localEmbed ι i v (proj ι i K (geometricLocalization ι v ((x v).val (σ, τ)))) := by
  rw [← restrictBand_cocycle x v s σ τ]
  apply Points.ext
  intro y
  exact (AdelicComplex.restrictBand_eval (v := v)
    ((cocycle s x).val (decomp ι v σ, decomp ι v τ)) i (present ι i y)).symm

/-- A local band comparison gives a total change with trivial second coordinate. -/
def LocalChange.ofBandComparison (c : LevelCocycle ι i) (s : Sections ι) (x : Cocycles F)
    (b : D → LevelPoints ι i K) (hb : Continuous b)
    (he : ∀ σ τ, c.val (decomp ι v σ, decomp ι v τ) * b (σ * τ) =
      b σ * (decomp ι v σ • b τ) * proj ι i K (geometricLocalization ι v ((x v).val (σ, τ)))) :
    LocalChange v (ofGlobal c) (ofBand (cocycle s x) i) where
  t σ := localEmbed ι i v (b σ)
  u := 1
  continuous_t := continuous_of_discreteTopology.comp hb
  first σ τ := by
    rw [localA_ofGlobal, localA_ofShapiro, ← map_mul, he, map_mul, map_mul, localEmbed_smul]
  second σ := by
    simp only [Cocycle.localB, ofGlobal, ofBand, map_one, smul_one, localEmbed,
      MonoidHom.comp_apply, isogeny_embed, one_mul]

end AdelicLevel

/-- Local comparison identifies the specialized classes and degree-two detection
then identifies the two adelic images at the given finite index. -/
theorem finiteAdelicComparison_of_local (hl : FiniteLocalComparisonStatement.{u})
    (hd : AdelicLevel.DetectionStatement.{u}) : FiniteAdelicComparisonStatement.{u} := by
  intro F _ _ ι i hi x hx W hW
  induction x using Quotient.inductionOn with
  | _ c =>
    apply hd F ι i (AdelicLevel.ofGlobal c) (AdelicLevel.ofBand
      (cocycle (decompositionSection ι) (LocalExtensions.representatives W)) i)
    intro v
    obtain ⟨b, hb, he⟩ := hl F ι i hi c hx v (W v) (hW v) (LocalSection.ofExtension (W v))
    exact ⟨AdelicLevel.LocalChange.ofBandComparison c (decompositionSection ι)
      (LocalExtensions.representatives W) b hb he⟩

end Langlands.Endoscopy.Rigid.Global
