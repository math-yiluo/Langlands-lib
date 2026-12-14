import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateAmplify
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateCoordinatesProof

/-! # Diagonal arithmetic comparison on powers -/
noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.AbelianScheme.Tate.PrimeAdic
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount
open CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open private FixedTuple.traitGeometricSpectrumChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius

private theorem diagonalIso {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [Preadditive C] [Preadditive D] (F G : C ⥤ D) [F.Additive] [G.Additive]
    {A P : C} {m : ℕ} (ι : Fin m → (A ⟶ P)) (π : Fin m → (P ⟶ A))
    (h : ∀ i j, ι i ≫ π j = if i = j then 𝟙 A else 0)
    (hs : (∑ i, π i ≫ ι i) = 𝟙 P) (e : F.obj A ≅ G.obj A) :
    ∃ w : F.obj P ≅ G.obj P, ∀ i, w.hom ≫ G.map (π i) = F.map (π i) ≫ e.hom := by
  have extπ (H : C ⥤ D) [H.Additive] (f : H.obj P ⟶ H.obj P)
      (hf : ∀ i, f ≫ H.map (π i) = H.map (π i)) : f = 𝟙 _ := by
    have he : (∑ i, H.map (π i) ≫ H.map (ι i)) = 𝟙 _ := by
      simp only [← H.map_comp, ← H.map_sum, hs, H.map_id]
    calc
      f = f ≫ (∑ i, H.map (π i) ≫ H.map (ι i)) := by rw [he, Category.comp_id]
      _ = _ := by
        simp only [Preadditive.comp_sum, ← Category.assoc, hf]
        exact he
  have diag (H I : C ⥤ D) [H.Additive] [I.Additive] (a : H.obj A ⟶ I.obj A) :
      ∃ f : H.obj P ⟶ I.obj P, ∀ i, f ≫ I.map (π i) = H.map (π i) ≫ a := by
    refine ⟨∑ j, H.map (π j) ≫ a ≫ I.map (ι j), fun i => ?_⟩
    rw [Preadditive.sum_comp, Finset.sum_eq_single i]
    · simp [← I.map_comp, h]
    · intro j _ hj
      simp [← I.map_comp, h, hj]
    · simp
  obtain ⟨f, hf⟩ := diag F G e.hom
  obtain ⟨g, hg⟩ := diag G F e.inv
  refine ⟨⟨f, g, extπ F _ ?_, extπ G _ ?_⟩, hf⟩
  · intro i; rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, e.hom_inv_id, Category.comp_id]
  · intro i; rw [Category.assoc, hf, ← Category.assoc, hg, Category.assoc, e.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

theorem virtualAmplification {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X : VirtualTwist v r) (m : ℕ) : VirtualAmplificationStatement X m := by
  obtain ⟨P, ι, π, h, hs, H⟩ := virtualPowerCoordinates X.abelian m
  let G := CoefficientExtension.inclusion (C := AbelianScheme (Spec (.of (LocalResidueClosure v.1))))
    (PrimeLocalIntegers p)
  let F := baseChange X.φ
  obtain ⟨w, hw⟩ := diagonalIso (F ⋙ G) G ι π h hs X.twist
  let Y : VirtualTwist v r := ⟨X.period_pos, P, X.φ, X.arithmetic, w⟩
  let Q := Rationalization.inclusion (C := AbelianScheme (Spec (.of (LocalResidueClosure v.1))))
  obtain ⟨e, he⟩ := H ℚ (RationalCategory _) Q
  refine ⟨Y, ι, π, e, h, hs, he, ?_⟩
  let hc := FixedTuple.traitGeometricSpectrumChar (v := v)
  let fr := relativeFrobenius Fact.out hc r X.arithmetic
  let R := primeToPRationalization p (Spec (.of (LocalResidueClosure v.1)))
  have compat {A B : AbelianScheme (Spec (.of (LocalResidueClosure v.1)))} (f : A ⟶ B) :
      R.map (G.map f) = Q.map f := homPToHom0_homToHomP p f
  have hcomp (i : Fin m) : Y.frobenius.asHom ≫ Q.map (π i) = Q.map (π i) ≫ X.frobenius.asHom := by
    have hi : R.map w.hom ≫ Q.map (π i) = Q.map (F.map (π i)) ≫ R.map X.twist.hom := by
      have hh := congrArg (fun f => R.map f) (hw i)
      rw [R.map_comp, R.map_comp] at hh
      rw [Functor.comp_map, compat, compat] at hh
      exact hh
    change (Q.map (fr P) ≫ R.map w.hom) ≫ Q.map (π i) = Q.map (π i) ≫ Q.map (fr X.abelian) ≫ R.map X.twist.hom
    rw [Category.assoc, hi, ← Category.assoc, ← Category.assoc, ← Q.map_comp, ← Q.map_comp,
        relativeFrobenius_naturality]
  apply Matrix.ext
  intro i j
  apply End.ext
  refine (he Y.frobenius i j).trans ?_
  change Q.map (ι j) ≫ Y.frobenius.asHom ≫ Q.map (π i) = (Matrix.scalar (Fin m) X.frobenius i j).asHom
  rw [hcomp, ← Category.assoc, ← Q.map_comp, h, Matrix.scalar_apply]
  by_cases hij : i = j
  · subst j; simp
  · simp [hij, Ne.symm hij]

end Langlands.Shimura.PEL.KottwitzPointCount
