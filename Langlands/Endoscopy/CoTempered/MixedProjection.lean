import Langlands.Endoscopy.CoTempered.MixedTableScope

/-! # Restricting induction to a family of the Jacquet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR MixedEndpoint MixedTableScope
open scoped Classical
universe t v k i g r o w f
namespace MixedProjection
variable {U : Type*} (p : U → Prop)

/-- Delete the coordinates outside the given family. -/
def project : Module.End ℕ (U →₀ ℕ) where
  toFun := Finsupp.filter p
  map_add' := fun _ _ => Finsupp.filter_add
  map_smul' := fun _ _ => Finsupp.filter_smul

/-- Induce only on input columns in the family. -/
def cut (I : Module.End ℕ (U →₀ ℕ)) : Module.End ℕ (U →₀ ℕ) := I.comp (project p)

/-- The consequences of preservation of the family by the Jacquet operator.
The derivative is unchanged throughout. -/
structure Laws (F : Module.End ℕ (U →₀ ℕ)) : Prop where
  inside : ∀ I u, p u → cut p I (atom u) = I (atom u)
  support : ∀ I u z, cut p I (atom u) z ≠ 0 → p u
  commutes : ∀ I : Module.End ℕ (U →₀ ℕ), (∀ v, F (I v) = I (F v)) →
    ∀ v, F (cut p I v) = cut p I (F v)
  pair : ∀ A L R D, PairDerivative F A L R D →
    PairDerivative F (cut p A) (cut p L) (cut p R) (cut p D)
  endpoint : ∀ A L R D temp σ q v, p σ → Pure p (A (atom σ)) →
    Row F A L R D temp σ q v →
    Nonempty (Row F (cut p A) (cut p L) (cut p R) (cut p D) temp σ q v)

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K}

/-- Membership of a group fiber in the chosen family and degree parity. -/
def keep (G : Index (Quadratic V)) (z : TableIrr B) : Prop := Within G (B.index z.1)

end MixedProjection
open MixedProjection

/-- Every actual Jacquet operator preserves the family if its Levis do.
The cut induction operators satisfy the pair and endpoint identities. -/
def MixedProjectionStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    (T : JacquetTable B W) {E : Type f} [Field E] [TopologicalSpace E]
    (D : TableJacquetData B E W) (G : Index (Quadratic V)),
    D.Actual T.jac → (∀ H m H', D.levi H m H' ≠ none → Within (B.index H) (B.index H')) →
    (∀ τ : TableOcc B, keep G τ.code ↔ Within G τ.key.G) ∧
    ∀ b d, Laws (keep (B := B) G) (T.jac b d)

#check MixedProjectionStatement
end Langlands.Endoscopy.CoTempered
