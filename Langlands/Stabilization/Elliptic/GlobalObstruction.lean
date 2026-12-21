import Langlands.Stabilization.Elliptic.FirstObstruction

/-! # The regular elliptic obstruction and κ-inversion -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme Global

open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace RegularDatum

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : RegularDatum F G)

/-- An adelic class is rationally represented if it contains an extended section. -/
def MeetsRational (a : AdelicClasses F G r.geometricClass) : Prop :=
  ∃ x : SectionPoints F G, ConjClasses.mk (extendSection F G (Adeles F) x) = a.val

/-- The graph of the obstruction on adelic classes. Every representative must give
this character by Tate–Nakayama evaluation on the subgroup of locally liftable points. -/
def HasObstruction (a : AdelicClasses F G r.geometricClass) (χ : kottwitzGroup r.a →* ℂˣ) : Prop :=
  ∀ γA : AdelicGroupPoints F G, ConjClasses.mk γA = a.val →
    ∃ y : TorusAdeleH1 F r.a.scTorus, r.HasFirstClass γA y ∧
      ∀ κ : kottwitzGroup r.a, HasAdelicTorusValue F r.a.scTorus y κ.val (χ κ)

end RegularDatum

/-- Kottwitz (1986), §§6.2–6.6 and (9.6.4) on strongly regular elliptic classes. -/
def GlobalObstructionStatement : Prop :=
  GlobalTorusTateNakayamaStatement →
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : RegularDatum F G), r.IsRegularElliptic →
    Finite (kottwitzGroup r.a) ∧
    ∀ a : AdelicClasses F G r.geometricClass,
      (∃! χ, r.HasObstruction a χ) ∧
      ∀ χ, r.HasObstruction a χ →
        (χ = 1 ↔ r.MeetsRational a) ∧ (χ = 1 ↔ a ∈ Set.range (localize F G r.geometricClass)) ∧
        ∀ [Fintype (kottwitzGroup r.a)],
          (Fintype.card (kottwitzGroup r.a) : ℂ)⁻¹ * (∑ κ, (χ κ : ℂ)) =
            (Set.range (localize F G r.geometricClass)).indicator (fun _ => (1 : ℂ)) a

/-- The obstruction character obtained from the unique graph value. -/
def obstruction (h : GlobalObstructionStatement) (d : GlobalTorusTateNakayamaStatement)
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : RegularDatum F G) (hr : r.IsRegularElliptic) (a : AdelicClasses F G r.geometricClass) :
    kottwitzGroup r.a →* ℂˣ := ((h d r hr).2 a).1.exists.choose

end Langlands.Stabilization.Elliptic
