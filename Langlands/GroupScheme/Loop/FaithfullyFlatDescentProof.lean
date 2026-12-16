import Langlands.GroupScheme.Loop.FaithfullyFlatDescent
import Langlands.GroupScheme.Lie.AffineCoordinates
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

universe u
open AlgebraicGeometry CategoryTheory
namespace Langlands.GroupScheme.Loop
open AffinePointDescent

variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k} (f : A ⟶ B)
  (hf : f.hom.toRingHom.FaithfullyFlat)

include hf in
private theorem coefficient (x : B) (h : (inl f).hom x = (inr f).hom x) :
    ∃ a, f.hom a = x := by
  let : Algebra A B := f.hom.toRingHom.toAlgebra
  have : Module.FaithfullyFlat A B := hf
  change x ∈ Set.range (algebraMap A B)
  rw [← (Algebra.IsEffective.of_faithfullyFlat A B).eqLocus_includeLeft_includeRight]
  exact h

include hf in
private theorem power (x : PowerSeries B)
    (h : discMap (inl f) x = discMap (inr f) x) : ∃ y, discMap f y = x := by
  have aux (n : ℕ) : ∃ a, f.hom a = PowerSeries.coeff n x := by
    apply coefficient f hf
    exact congrArg (fun z : PowerSeries (square f) => PowerSeries.coeff n z) h
  choose a ha using aux
  refine ⟨PowerSeries.mk a, ?_⟩
  change PowerSeries.map f.hom.toRingHom (PowerSeries.mk a) = x
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  exact ha n

include hf in
private theorem laurent (x : LaurentSeries B)
    (h : puncturedMap (inl f) x = puncturedMap (inr f) x) : ∃ y, puncturedMap f y = x := by
  have aux (n : ℤ) : ∃ a, f.hom a = x.coeff n :=
    coefficient f hf _ (congrArg (fun z : LaurentSeries (square f) => z.coeff n) h)
  choose a ha using aux
  have hs : (Function.support a).IsPWO := by
    apply x.isPWO_support.mono
    intro n hn
    rw [HahnSeries.mem_support, ← ha n]
    exact fun e => hn (hf.injective (e.trans (map_zero f.hom).symm))
  refine ⟨⟨a, hs⟩, ?_⟩
  ext n
  exact ha n

private theorem descend {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]
    {U V W : CommAlgCat.{u} R} (i : U ⟶ V) (p q : V ⟶ W)
    (hi : Function.Injective i.hom) (he : ∀ b, p.hom b = q.hom b → ∃ a, i.hom a = b)
    (x : G.affinePoints V) (hx : G.affinePointMap p x = G.affinePointMap q x) :
    ∃! y : G.affinePoints U, G.affinePointMap i y = x := by
  let e := Lie.pointCoordinates (A := V) G
  let d := Lie.pointCoordinates (A := U) G
  have eq : p.hom.comp (e x) = q.hom.comp (e x) := by
    rw [← Lie.pointCoordinates_naturality, ← Lie.pointCoordinates_naturality]
    exact congrArg (Lie.pointCoordinates (A := W) G) hx
  let t := (e x).codRestrict i.hom.range (fun b => he _ (DFunLike.congr_fun eq b))
  let j := AlgEquiv.ofInjective i.hom hi
  let y := d.symm (j.symm.toAlgHom.comp t)
  have hy : G.affinePointMap i y = x := by
    apply e.injective
    change Lie.pointCoordinates G (Lie.affineMap G i.hom y) = e x
    rw [Lie.pointCoordinates_naturality]
    change i.hom.comp (d (d.symm _)) = e x
    rw [Equiv.apply_symm_apply]
    ext b
    exact congrArg Subtype.val (j.apply_symm_apply (t b))
  refine ⟨y, hy, ?_⟩
  intro z hz
  have hz' := congrArg e (hz.trans hy.symm)
  change Lie.pointCoordinates G (Lie.affineMap G i.hom z) =
    Lie.pointCoordinates G (Lie.affineMap G i.hom y) at hz'
  rw [Lie.pointCoordinates_naturality, Lie.pointCoordinates_naturality] at hz'
  apply d.injective
  ext b
  exact hi (DFunLike.congr_fun hz' b)

theorem descent : FaithfullyFlatDescentStatement.{u} := by
  intro k G hG A B f hf
  constructor
  · exact descend G ((disc k).map f) ((disc k).map (inl f)) ((disc k).map (inr f))
      (PowerSeries.map_injective _ hf.injective) (power f hf)
  · refine descend G ((punctured k).map f) ((punctured k).map (inl f))
      ((punctured k).map (inr f)) ?_ (laurent f hf)
    intro x y h
    apply HahnSeries.coeff_injective
    funext n
    exact hf.injective (congrArg (fun z : LaurentSeries B => z.coeff n) h)

end Langlands.GroupScheme.Loop
