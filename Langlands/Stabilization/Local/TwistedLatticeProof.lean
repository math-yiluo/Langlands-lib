import Langlands.Stabilization.Local.TwistedLattice
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.GroupScheme.Torus.RationalCharacterSeparation

/-! # Identification of the two height images by their fibres -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Weighted
open Langlands.Stabilization.Local.Weighted Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe v

/-- Two additive maps with the same fibres identify their images. -/
private theorem rangeEquiv {D U W : Type*} [AddGroup D] [AddGroup U] [AddGroup W]
    (f : D →+ U) (g : D →+ W) (same : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ e : f.range ≃+ g.range, ∀ x, e (f.rangeRestrict x) = g.rangeRestrict x := by
  choose s hs using f.rangeRestrict_surjective
  let r := fun a => g.rangeRestrict (s a)
  have hr (x : D) : r (f.rangeRestrict x) = g.rangeRestrict x := by
    exact Subtype.ext ((same _ x).mp (congrArg Subtype.val (hs (f.rangeRestrict x))))
  let E : f.range →+ g.range := AddMonoidHom.mk' r (by
    intro a b
    obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective a
    obtain ⟨y, rfl⟩ := f.rangeRestrict_surjective b
    rw [← map_add, hr, hr, hr, map_add])
  have hE (x : D) : E (f.rangeRestrict x) = g.rangeRestrict x := hr x
  have bij : Function.Bijective E := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective a
      obtain ⟨y, rfl⟩ := f.rangeRestrict_surjective b
      rw [hE, hE] at hab
      exact Subtype.ext ((same x y).mpr (congrArg Subtype.val hab))
    · intro a
      obtain ⟨x, rfl⟩ := g.rangeRestrict_surjective a
      exact ⟨_, hE x⟩
  exact ⟨AddEquiv.ofBijective E bij, hE⟩

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F)

/-- Pointwise fixedness over the local field implies equality of algebraic characters. -/
private theorem fixed_of_points (hd : ReductiveRationalPointDensityStatement.{0})
    (χ : fixedCharacters M.G (rationalPoints.mapEquiv M.α)) :
    characterRestrict M.α.hom χ.val = χ.val := by
  let := M.D.reductive.smooth
  let := Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
    F M.G.X.left M.G.X.hom
  let ψ := characterRestrict M.α.hom χ.val
  have h (x : rationalPoints M.G) : rationalCharacterEval ψ x =
      rationalCharacterEval χ.val x :=
    (rationalCharacterEval_characterRestrict M.α.hom χ.val x).trans (χ.property x)
  have eq : ψ.toMul = χ.val.toMul := by
    apply Grp.hom_ext
    apply hom_ext_of_denseRationalPoints (hd F M.G M.D.reductive)
    intro x
    exact (Gm.affinePointsEquiv _).injective (h x)
  exact congrArg Additive.ofMul eq

/-- Evaluate the projection on the fixed characters and identify the resulting lattice. -/
theorem twistedLattice : TwistedLatticeStatement.{v} := by
  intro hl hd F _ _ _ _ _ M G _ A₀ i E _ _ _ R Rr m δ V
  let H := projectedHeight M.G V.project
  have hlat := hl Rr V.f V.fM (rationalPoints.mapEquiv M.α) V.project V.pair
    V.pair_separates V.pair_project V.realizesPairing
  refine ⟨hlat.2.2.1, hlat.2.2.2.1, ?_⟩
  have pairing (χ : fixedCharacters M.G (rationalPoints.mapEquiv M.α))
      (x : Additive (rationalPoints M.G)) :
      V.pair χ (H x) = twistedLog M.α x ⟨χ.val, fixed_of_points M hd χ⟩ :=
    V.pair_project χ (localHeight M.G x.toMul).toAdd
  have same (x y) : twistedLog M.α x = twistedLog M.α y ↔ H x = H y := by
    constructor
    · intro h
      apply V.pair_separates
      intro χ
      rw [pairing, pairing, h]
    · intro h
      funext χ
      let ψ : fixedCharacters M.G (rationalPoints.mapEquiv M.α) := ⟨χ.val, by
        intro a
        change rationalCharacterEval χ.val (rationalPoints.map M.α.hom a) = _
        rw [← rationalCharacterEval_characterRestrict, χ.property]⟩
      exact (pairing ψ x).symm.trans ((congrArg (V.pair ψ) h).trans (pairing ψ y))
  obtain ⟨e, he⟩ := rangeEquiv _ _ same
  refine ⟨e, fun x => ?_⟩
  change e (0 + (twistedLog M.α).rangeRestrict (Additive.ofMul x)) = _
  rw [zero_add]
  exact he _

end Langlands.Stabilization.Local.Twisted
