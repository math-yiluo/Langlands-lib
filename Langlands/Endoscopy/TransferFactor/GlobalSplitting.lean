import Langlands.Endoscopy.Data.SplittingPairing
import Langlands.Endoscopy.TransferFactor.GlobalRoots
import Langlands.Galois.RestrictedRamification.PlaceEmbeddings
import Langlands.GroupScheme.Lie.BaseChange

/-! # Localization of the global splitting invariant -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Galois
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.TwistedConjugacy

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

variable {F : Type u} [Field F] [NumberField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (v : Places F)

local notation "K" => AlgebraicClosure F
local notation "M" => Completion F v
local notation "Ω" => AlgebraicClosure (Completion F v)

/-- Scalar extension of a torus to the completion. -/
abbrev localTorus := (CommGroupScheme.baseChange (algebraBaseMap F M)).obj T

variable (emb : AlgebraicClosure F →ₐ[F] AlgebraicClosure (Completion F v))

/-- On points, first extend coefficients and then view the result as a point of
`T` base changed to the completion. -/
def localTorusMap : Lie.AffinePoints T.toGrp K →* Lie.AffinePoints (localTorus T v).toGrp Ω :=
  (Lie.affineBaseChangeEquiv F M T.toGrp Ω).symm.toMonoidHom.comp (Lie.affineMap T.toGrp emb)

theorem localTorusMap_equivariant (σ : Gal(Ω/M)) (x : Lie.AffinePoints T.toGrp K) :
    localTorusMap T v emb (decompositionMonoidHom M emb σ • x) = σ • localTorusMap T v emb x := by
  let e := Lie.affineBaseChangeEquiv F M T.toGrp Ω
  apply e.injective
  change e (e.symm (Lie.affineMap T.toGrp emb
      (Lie.affineMap T.toGrp (decompositionMonoidHom M emb σ).toAlgHom x))) =
    e (Lie.affineMap ((Langlands.GroupScheme.baseChange (algebraBaseMap F M)).obj T.toGrp)
        σ.toAlgHom (e.symm (Lie.affineMap T.toGrp emb x)))
  unfold e
  rw [MulEquiv.apply_symm_apply, Lie.affineBaseChangeEquiv_naturality, MulEquiv.apply_symm_apply,
    ← Lie.affineMap_comp, ← Lie.affineMap_comp]
  have he : emb.comp (decompositionMonoidHom M emb σ).toAlgHom =
      (σ.toAlgHom.restrictScalars F).comp emb := by
    ext y
    exact decompositionMonoidHom_apply emb σ y
  rw [he]

/-- Restrict the Galois argument of a cocycle and extend its coefficients. -/
def localTorusCocycle (z : Cocycle Gal(K/F) (Lie.AffinePoints T.toGrp K)) :
    Cocycle Gal(Ω/M) (Lie.AffinePoints (localTorus T v).toGrp Ω) :=
  ⟨fun σ => localTorusMap T v emb (z.val (decompositionMonoidHom M emb σ)), fun σ τ => by
    simp only [map_mul, z.property, localTorusMap_equivariant]⟩

/-- Localization before the local constancy condition. -/
def localTorusClass : H1 Gal(K/F) (Lie.AffinePoints T.toGrp K) →
    H1 Gal(Ω/M) (Lie.AffinePoints (localTorus T v).toGrp Ω) :=
  Quotient.lift (fun z => Quotient.mk _ (localTorusCocycle T v emb z)) (by
    rintro z z' ⟨a, ha⟩
    refine Quotient.sound ⟨localTorusMap T v emb a, fun σ => ?_⟩
    change localTorusMap T v emb (z'.val (decompositionMonoidHom M emb σ)) =
      (localTorusMap T v emb a)⁻¹ * localTorusMap T v emb (z.val (decompositionMonoidHom M emb σ)) *
        (σ • localTorusMap T v emb a)
    rw [ha, map_mul, map_mul, map_inv, localTorusMap_equivariant])

/-- The localization map `H¹(F,T) → H¹(Fᵥ,T)` of LS §2.3.5. -/
def localizeTorusH1 (c : TorusH1 F K T) : TorusH1 M Ω (localTorus T v) :=
  ⟨localTorusClass T v emb c.val, by
    obtain ⟨z, hz, h⟩ := c.property
    refine ⟨localTorusCocycle T v emb z, ?_, congrArg (localTorusClass T v emb) h⟩
    exact (hz.comp_continuous (continuous_decompositionMonoidHom (Kv := M) emb)).comp (localTorusMap T v emb)⟩

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (a : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] (dsc : GaloisPinningData F (AlgebraicClosure F) a.cover)
    (aData : splitCharacters F (AlgebraicClosure F) a.torus → (AlgebraicClosure F)ˣ)

/-- The global `λ(T_sc)` with `a`-data transported from `T`. -/
abbrev IsGlobalSplittingInvariant (c : TorusH1 F K a.scTorus) : Prop :=
  IsSplittingClass F K a dsc aData c

/-- The local image of the global splitting class at the chosen place. -/
def IsSplittingImage (c : TorusH1 M Ω (localTorus a.scTorus v)) : Prop :=
  ∃ y : TorusH1 F K a.scTorus, IsGlobalSplittingInvariant a dsc aData y ∧ localizeTorusH1 a.scTorus v emb y = c

end Langlands.Endoscopy.TransferFactor.Global
