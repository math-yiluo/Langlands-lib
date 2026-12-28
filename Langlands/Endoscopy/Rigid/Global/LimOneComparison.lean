import Langlands.Endoscopy.Rigid.Global.AdelicComplex
import Langlands.Endoscopy.Rigid.Global.Admissible

/-! # Degree-one cocycles and the derived inverse-limit comparison

The two halves of Kaletha, *Global rigid inner forms*, Lemma 3.5.3,
are expressed along the successor arrows of the tower. The adelic
compatibility equation uses the convention of `AdelicComplex.Change`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois Resolution

universe u

variable {F : Type u} [Field F] [NumberField F]

local notation "Ā" => GeometricAdeles F

/-- The principal embedding of the global points into the first adelic torus. -/
def Resolution.principalEmbed (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F) :
    LevelPoints ι i (AlgebraicClosure F) →* AdelicT ι i :=
  (embed ι i Ā).comp (LevelPoints.adelize ι i)

namespace Resolution

variable {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i j : Index F}

theorem principalEmbed_smul (σ : Gal(AlgebraicClosure F/F)) (p : LevelPoints ι i (AlgebraicClosure F)) :
    principalEmbed ι i (σ • p) = σ • principalEmbed ι i p := by
  change embed ι i Ā (LevelPoints.adelize ι i (σ • p)) = _
  rw [LevelPoints.adelize_smul, embed_smul]
  rfl

theorem isogeny_principalEmbed (p : LevelPoints ι i (AlgebraicClosure F)) :
    isogeny ι i Ā (principalEmbed ι i p) = 1 := isogeny_embed _ _ _ _

theorem downT_principalEmbed (h : i ≤ j) (p : LevelPoints ι j (AlgebraicClosure F)) :
    downT ι Ā h (principalEmbed ι j p) = principalEmbed ι i (LevelPoints.transition ι (AlgebraicClosure F) h p) := by
  change downT ι Ā h (embed ι j Ā (LevelPoints.adelize ι j p)) =
    embed ι i Ā (LevelPoints.adelize ι i (LevelPoints.transition ι (AlgebraicClosure F) h p))
  rw [downT_embed, LevelPoints.transition_adelize]

end Resolution

namespace AdelicComplex

/-- A continuous degree-one cocycle of the adelic two-term complex at `i`. -/
structure LevelOneCocycle (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F) where
  t : Gal(AlgebraicClosure F/F) → AdelicT ι i
  u : AdelicU ι i
  continuous_t : Continuous t
  closed : ∀ σ τ, t (σ * τ) = t σ * (σ • t τ)
  compatible : ∀ σ, σ • u = isogeny ι i Ā (t σ) * u

namespace LevelOneCocycle

variable {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i j : Index F}

/-- Transition on degree-one cocycles. -/
def down (h : i ≤ j) (E : LevelOneCocycle ι j) : LevelOneCocycle ι i where
  t σ := downT ι Ā h (E.t σ)
  u := downU ι Ā h E.u
  continuous_t := continuous_of_discreteTopology.comp E.continuous_t
  closed σ τ := by
    rw [E.closed, map_mul, downT_smul]
  compatible σ := by
    rw [← downU_smul, E.compatible, map_mul, downU_isogeny]

end LevelOneCocycle
end AdelicComplex

open AdelicComplex

/-- If principal images of global crossed homomorphisms form a successor
boundary of adelic hypercocycles, the global cohomology classes already form a
successor boundary. The parameters `p n` allow principal crossed homomorphisms. -/
def LimOneInjectivityStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (S : Tower F), S.Admissible ι →
    ∀ (δ : ∀ n, Gal(AlgebraicClosure F/F) → LevelPoints ι (S.stage n) (AlgebraicClosure F))
      (E : ∀ n, LevelOneCocycle ι (S.stage n)),
      (∀ n, Continuous (δ n)) → (∀ n σ τ, δ n (σ * τ) = δ n σ * (σ • δ n τ)) →
      (∀ n σ, (E n).t σ = principalEmbed ι _ (δ n σ) *
        ((E (n + 1)).down (S.mono (Nat.le_succ n))).t σ) →
      (∀ n, ((E (n + 1)).down (S.mono (Nat.le_succ n))).u = (E n).u) →
      ∃ (z : ∀ n, Gal(AlgebraicClosure F/F) → LevelPoints ι (S.stage n) (AlgebraicClosure F))
        (p : ∀ n, LevelPoints ι (S.stage n) (AlgebraicClosure F)),
        (∀ n, Continuous (z n)) ∧ (∀ n σ τ, z n (σ * τ) = z n σ * (σ • z n τ)) ∧
        ∀ n σ, δ n σ * (σ • p n) =
          z n σ * (LevelPoints.transition ι (AlgebraicClosure F) (S.mono (Nat.le_succ n)) (z (n + 1) σ))⁻¹ * p n

/-- Every sequence of adelic hypercocycles is a principal sequence plus a
successor boundary, with equality of cocycles (not just classes). -/
def LimOneSurjectivityStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (S : Tower F), S.Admissible ι →
    ∀ L : ∀ n, LevelOneCocycle ι (S.stage n),
      ∃ (z : ∀ n, Gal(AlgebraicClosure F/F) → LevelPoints ι (S.stage n) (AlgebraicClosure F))
        (E : ∀ n, LevelOneCocycle ι (S.stage n)),
        (∀ n, Continuous (z n)) ∧ (∀ n σ τ, z n (σ * τ) = z n σ * (σ • z n τ)) ∧
        (∀ n σ, (L n).t σ = principalEmbed ι _ (z n σ) * (E n).t σ /
          ((E (n + 1)).down (S.mono (Nat.le_succ n))).t σ) ∧
        (∀ n, (L n).u = (E n).u / ((E (n + 1)).down (S.mono (Nat.le_succ n))).u)

/-- The two parts of the first derived inverse-limit comparison. -/
def LimOneComparisonStatement : Prop :=
  LimOneInjectivityStatement.{u} ∧ LimOneSurjectivityStatement.{u}

end Langlands.Endoscopy.Rigid.Global
