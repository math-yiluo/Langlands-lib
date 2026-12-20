import Langlands.Endoscopy.Weighted.PairedRegularIdentity
import Langlands.Endoscopy.Weighted.PairedStableNormalization
import Langlands.Endoscopy.Weighted.ToralCentralizers

/-! # Centralizer normalization on the graph of regular parameters -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel NNReal
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

universe u g v w i j k s t

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type g} [Group Γ] [Finite Γ]
  {π : UnramifiedQuotient F Γ}

/-- A torus in a geometric chart for the parameter, a stable recursion with this
common torus, and the node to evaluate. -/
structure RegularLieTower {A : BasedDatum} {r : Γ →* A.datum.Aut} {S : Set A.I}
    (b : RegularParameter π r S) where
  X : ToralPoint A (SeparableClosure F)
  orbit : toralOrbit S X = b.val
  T : CommGroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine T.X.left]
  hT : IsTorus T.toGrp
  e : A.X ≃ₗ[ℤ] geometricCharacters T
  chart : ToralChart S r π.proj X e
  sums : TorusLieTower.{u,v,w,i,j,k,s,t} T
  root : sums.Index

attribute [instance] RegularLieTower.affine

namespace RegularLieTower

section

variable {A : BasedDatum} {r : Γ →* A.datum.Aut} {S : Set A.I}
  {b : RegularParameter π r S} (D : RegularLieTower b)

/-- Value at the distinguished node for a given centralizer measure. -/
def Value (dt : pointMeasure D.T) (z : ℂ) : Prop :=
  ∃ v, D.sums.Evaluates dt v ∧ v D.root = z

/-- Evaluation with the prescribed mass of the positive subgroup. -/
def IsReductionValue (z : ℂ) : Prop :=
  ∃ dt, ReductionHaar D.e D.hT dt ∧ D.Value dt z

/-- The unique value with the reduction normalization. -/
def reductionValue : ℂ := Classical.epsilon D.IsReductionValue

end

/-- The two values are obtained from corresponding centralizer measures after
aligning the second chart with the transport of the first representative. -/
def MatchedValues {A B : BasedDatum} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ}
    (M : LeviPair ρ) (h : ToralUnits ψ (SeparableClosure F))
    {b : RegularParameter π ρ.first M.first} {c : RegularParameter π ρ.second M.second}
    (D : RegularLieTower b) (E : RegularLieTower c) (z y : ℂ) : Prop :=
  ∃ w : leviWeyl B M.second, weylPoint w.val (toralTransport ψ _ h D.X) = E.X ∧
    ∃ (dt : pointMeasure D.T) (du : pointMeasure E.T),
      PairedHaar ψ D.e (w.val.trans E.e) dt du ∧ D.Value dt z ∧ E.Value du y

end RegularLieTower

/-- The matched values range over exactly the common positive rescalings of
the reduction values. Thus the identity on the full graph can be tested with
the reduction normalization on each side separately. -/
def RegularLieNormalizationStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type g} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : UnramifiedQuotient F Γ) (h : ToralUnits ψ (SeparableClosure F))
    (j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second)
    (D : ∀ b : RegularParameter π ρ.first M.first, RegularLieTower b)
    (E : ∀ c : RegularParameter π ρ.second M.second, RegularLieTower c) : Prop :=
  GoodPrime ψ (ringChar 𝓀[F]) → IsUnit (Nat.card A.datum.weylGroup : SeparableClosure F) →
  MapsRegularParameters M π h j →
    (∀ b z, (D b).IsReductionValue z ↔ z = (D b).reductionValue) ∧
    (∀ c y, (E c).IsReductionValue y ↔ y = (E c).reductionValue) ∧
    (∀ b, (D b).MatchedValues M h (E (j b)) (D b).reductionValue (E (j b)).reductionValue) ∧
    (∀ b z y, (D b).MatchedValues M h (E (j b)) z y ↔
      ∃ a : ℝ≥0, 0 < a ∧ z = (a : ℂ)⁻¹ * (D b).reductionValue ∧
        y = (a : ℂ)⁻¹ * (E (j b)).reductionValue) ∧
    ∀ S T, (∀ b, (D b).MatchedValues M h (E (j b)) (S b) (T (j b))) →
      (PairedRegularIdentity M π j S T ↔
        PairedRegularIdentity M π j (fun b => (D b).reductionValue)
          (fun c => (E c).reductionValue))

end Langlands.Endoscopy.Weighted
