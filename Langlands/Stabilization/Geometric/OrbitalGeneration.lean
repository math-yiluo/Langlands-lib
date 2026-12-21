import Langlands.Stabilization.Geometric.OrbitalSupport
import Langlands.Stabilization.Geometric.CoefficientInduction

/-! # Transfer of the lower orbital terms by semisimple part -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F]

namespace AuxiliaryTransfer

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {V : Finset (Place F)} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (E : AuxiliaryTransfer D)

/-- Stable restriction followed by the pair image and projection to `p`. -/
def imageVector (p : ζ.Part V) (d : E.basis.ΔE) : D.U p :=
  if hs : d ∈ E.basis.Δ then
    if hj : ∃ j : D.delta p, E.image ⟨d, hs⟩ = some ⟨p, j⟩ then D.B p hj.choose
    else 0
  else 0

/-- Linear extension of the projected pair images on a source part. -/
def project (p : ζ.Part V) (q : E.character.Part V) : E.basis.U q →ₗ[ℂ] D.U p :=
  (Finsupp.linearCombination ℂ (fun j => E.imageVector p ⟨q, j⟩)).comp
    (E.basis.B q).repr.toLinearMap

end AuxiliaryTransfer

namespace OrbitalLevis

variable {A : CoefficientCase.{u,v,w,r} F} (L : OrbitalLevis A)

/-- An elliptic datum in a Levi, with the identity contribution
distinguished from the images of the proper elliptic pairs. -/
def EllipticImage (B : CoefficientCase.{u,v,w,r} F) (η : B.D.ΔE) : Prop :=
  (B.G.toMultipleGroup.IsQuasiSplit ∧ η ∈ B.C.Δell) ∨
    ∃ x ∈ B.C.lowerEll, (B.C.proper.aux x.1).image x.2 = some η

/-- Local transfer of a stable induced class after projection onto a pair of
semisimple parts. The zero alternative allows irrelevant terms. -/
def InductionTransfer (e : A.C.proper.reps.Index)
    {B : CoefficientFamilies.{u,v,w,r} (A.C.proper.aux e).basis}
    (K : OrbitalLevis (A.auxiliary e B)) : Prop :=
  ∀ i, ∀ ν ∈ (K.levi i).M.C.Δell, ∀ p q,
    let x := (A.C.proper.aux e).project p q ((K.levi i).indΔ ν q)
    x = 0 ∨ ∃ j η, EllipticImage (L.levi j).M η ∧ x = (L.levi j).indΔ η p

end OrbitalLevis

/-- Generation by induction on smaller groups, without assuming the support
of the lower orbital coefficients or vanishing of their nonstable entries. -/
def OrbitalGenerationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (S : CoefficientSystem.{u,v,w,r} F)
    (b : ∀ i, S.Lower i) (L : ∀ i, OrbitalLevis (S.problem i (b i))),
    S.IsSolution b →
    (∀ i, (L i).InvariantGenerated) →
    (∀ i j, ((L i).levi j).RestrictionLaws) →
    (∀ i e, (L i).InductionTransfer e (L (S.next i e))) →
    ∀ i, (L i).ProperGenerated ∧ (L i).ResidualGenerated ∧
      (S.families i (b i)).Covers orbital (L i).ΓE (L i).ΔE

end Langlands.Stabilization.Geometric
