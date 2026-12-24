import Langlands.Stabilization.Global.FamilyLifting
import Langlands.Endoscopy.Global.MatchingTensor
import Langlands.Endoscopy.Global.PlaceTests

/-! # Lifting at a simple coordinate through restricted tensor transfer -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Global

universe u i r

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : HeckeData F G}

/-- The entire infinite block and the selected finite places. -/
def transferBlocks (S : Finset (FinitePlace F)) : Finset (Block F) :=
  insert none (S.image some)

/-- Coordinates of joint infinite and finite Hecke factors in the local
test spaces used by the restricted tensor product. -/
structure HeckeData.BlockMaps (D : HeckeData F G) (σ : HeckeData.Symmetries F G)
    (O : OrbitalFamily.{0,0,0} (Block F)) where
  joint : D.infiniteTests σ →ₗ[ℂ] O.Local none
  place : ∀ p : FinitePlace F, D.localTests σ (.inr p) →ₗ[ℂ] O.Local (some p)

namespace HeckeData.BlockMaps
variable {σ : HeckeData.Symmetries F G} {O : OrbitalFamily.{0,0,0} (Block F)}
  (B : D.BlockMaps σ O)

def factors (u : D.infiniteTests σ) (v : ∀ p, D.localTests σ (.inr p)) : ∀ i, O.Local i
  | none => B.joint u
  | some p => B.place p (v p)

def tensor {E : Finset (Block F)} {S : Finset (FinitePlace F)} (h : E ⊆ transferBlocks S)
    (u : D.infiniteTests σ) (v : ∀ p, D.localTests σ (.inr p)) : O.Test E :=
  O.includeAt ⟨transferBlocks S,h⟩
    (PiTensorProduct.tprod ℂ (fun i : transferBlocks S => B.factors u v i.val))

end HeckeData.BlockMaps

namespace FamilySystem

/-- The same stable quotient evaluation on the transferred source and the
target. The unit outside the chosen stage is the reference test of each family. -/
structure BlockRealization (A : FamilySystem.{u,i,r} D L a) (e : A.E)
    (τ : HeckeData.Symmetries F G) where
  M : D.ProductLevels
  N : (A.H e).ProductLevels
  X : OrbitalFamily.{0,0,0} (Block F)
  Y : OrbitalFamily.{0,0,0} (Block F)
  matrix : MatchingFamily X Y
  source : D.BlockMaps τ X
  target : (A.H e).BlockMaps (A.σ e) Y
  E : Finset (Block F)
  inputs : matrix.Inputs E
  rows : Y.Q E →ₗ[ℂ] (A.Regular e → ℂ)
  bound : Finset (FinitePlace F)
  exceptional : ∀ S, bound ⊆ S → E ⊆ transferBlocks S
  source_eq : ∀ S (h : bound ⊆ S) (f : D.space) u v, f.val = D.restricted τ M.K S u v →
    A.transfer e f = rows (inputs.transfer (X.classOf E (source.tensor (exceptional S h) u v)))
  target_eq : ∀ S (h : bound ⊆ S) (g : A.Test e) u v,
    g.val = (A.H e).restricted (A.σ e) N.K S u v →
    A.imageAt e g = rows (Y.classOf E (target.tensor (exceptional S h) u v))

namespace BlockRealization
variable {A : FamilySystem.{u,i,r} D L a} {e : A.E} {τ : HeckeData.Symmetries F G}
    (B : A.BlockRealization e τ)

def joint : OrbitalPair (D.infiniteTests τ) ((A.H e).infiniteTests (A.σ e))
    (B.matrix.atPlace none).regular where
  transfer := LinearMap.pi fun j => ((B.matrix.atPlace none).row j).comp B.source.joint
  stable := LinearMap.pi fun j => ((B.Y.atPlace none).orbital j.val).comp B.target.joint

def place (p : FinitePlace F) :
    OrbitalPair (D.localTests τ (.inr p)) ((A.H e).localTests (A.σ e) (.inr p))
      (B.matrix.atPlace (some p)).regular where
  transfer := LinearMap.pi fun j =>
    ((B.matrix.atPlace (some p)).row j).comp (B.source.place p)
  stable := LinearMap.pi fun j =>
    ((B.Y.atPlace (some p)).orbital j.val).comp (B.target.place p)

end BlockRealization
end FamilySystem

/-- Local lifting on every regular row implies the reverse range inclusion
using the graph of transfer on restricted tensor quotients. -/
def BlockLiftingStatement : Prop :=
  PlaceTestsStatement → FiniteSlicesStatement → StandardModel.FinitePlaceProductStatement →
  HeckeLevelsStatement → RestrictedHeckeStatement → HeckeAssemblyStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type u} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : HeckeData F G}
    {A : FamilySystem.{u,i,r} D L a} {e : A.E} {τ : HeckeData.Symmetries F G}
    (B : A.BlockRealization e τ), (∃ f : D.symmetric τ, f.val 1 ≠ 0) →
    B.joint.Lifts → (∀ p, (B.place p).Lifts) → A.Lifts e

end Langlands.Stabilization.Global
