import Langlands.Ngo.CameralWallLift
import Langlands.Ngo.CameralConjugator
import Langlands.Ngo.ToralStabilizerCoordinates

/-! # Transporting the regular translate to the section -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open LocalSplitCell
open scoped CategoryTheory.MonObj
universe u
namespace Langlands.Ngo.Cameral.Wall
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    {L C U : Type u} [CommRing L] [CommRing C] [CommRing U] [Algebra k L] [Algebra k C] [Algebra k U]

local notation "P" => p.rootDatum
local notation "R" => toralInvariants k P
local notation "S" => toralAlgebra k (characterLattice p.torus)
local notation "D" => rootDiscriminant k P
local notation "spec" => algSpec (CommRingCat.of k)
local instance : IsAffineHom (Ga k).X.hom := VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1

private theorem transport {v : (spec).obj (op (CommAlgCat.of k L)) ⟶ Lie.vectorScheme G}
    {g : Lie.AffinePoints G C} {h : L →ₐ[k] C}
    (hg : b.act g ((spec).map (CommAlgCat.ofHom h).op ≫ v) =
      (spec).map (CommAlgCat.ofHom h).op ≫ v ≫ χ ≫ ε) (t : C →ₐ[k] U) :
    b.act (Lie.affineMap G t g) ((spec).map (CommAlgCat.ofHom (t.comp h)).op ≫ v) =
      ((spec).map (CommAlgCat.ofHom (t.comp h)).op ≫ v) ≫ χ ≫ ε := by
  have he := congrArg ((spec).map (CommAlgCat.ofHom t).op ≫ ·) hg
  rw [b.naturality, ← Category.assoc, ← Functor.map_comp, ← Category.assoc,
    ← Functor.map_comp] at he
  rw [Category.assoc]
  exact he

private theorem map_translate {r : p.rootIndex} {xp : Ga k ⟶ G}
    (hp : VectorGroup.IsTorusEquivariant p.inclusion xp (p.rootDatum.root r))
    {x : S →ₐ[k] L} {ξ : lieKernel p.torus.toGrp L} (hξ : IsToralTangent ξ x)
    (t : L →ₐ[k] U) {c : U} (hd : t (x (toralLinear k (p.rootDatum.root r))) * c = -1) :
    (spec).map (CommAlgCat.ofHom t).op ≫ Lie.vectorPoints G L (toralVector p ξ +
      Kostant.extend L (Lie.targetMapLinear xp k (gaEpsilon k))) =
    Lie.vectorPoints G U (G.adjoint U (point xp c)
      (toralVector p (lieKernelMap p.torus.toGrp t ξ))) := by
  rw [adjoint_point_of_mul p hp (hξ.map t) hd, ← Lie.vectorPoints_naturality]
  apply congrArg (Lie.vectorPoints G U)
  change lieKernelMapLinear G t (_ + _) = _
  rw [map_add, Kostant.map_extend, toralVector_map]
  rfl

private theorem toral_conjugator (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ)
    {y : S →ₐ[k] U} {ξ : lieKernel p.torus.toGrp U} (hξ : IsToralTangent ξ y)
    {g u : Lie.AffinePoints G U}
    (hg : b.act g (Lie.vectorPoints G U (G.adjoint U u (toralVector p ξ))) =
        Lie.vectorPoints G U (G.adjoint U u (toralVector p ξ)) ≫ χ ≫ ε) :
    Lie.vectorPoints G U (G.adjoint U (g * u) (toralVector p ξ)) =
      (spec).map (CommAlgCat.ofHom (y.comp (R).val)).op ≫ ε := by
  rw [hb, ← Category.assoc, hχ.adjoint_eq] at hg
  rw [map_mul, Module.End.mul_apply, hg]
  have he : Lie.vectorPoints G U (toralVector p ξ) ≫ χ =
      (spec).map (CommAlgCat.ofHom y).op ≫ toralCover k P := hχ.toral_eq hξ
  rw [he, toralCover, ← Functor.map_comp]
  rfl

/-- A regular translate at one root admits a faithfully flat extension on
which the local lifting property holds for every further algebra. -/
theorem localLift_of_regular (hc : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    {j : affinePointFunctor (regularCentralizer b ε) ⟶ fixed k P} (hj : IsComparison p b ε j)
    {r : p.rootIndex} {xp : Ga k ⟶ G}
    (hp : VectorGroup.IsTorusEquivariant p.inclusion xp (p.rootDatum.root r))
    {x : S →ₐ[k] L} {ξ : lieKernel p.torus.toGrp L} (hξ : IsToralTangent ξ x)
    (hr : Set.range (Lie.vectorPoints G L (toralVector p ξ +
      Kostant.extend L (Lie.targetMapLinear xp k (gaEpsilon k)))).left ⊆ lieRegular p b) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C) (h : L →ₐ[k] C),
      h.toRingHom.FaithfullyFlat ∧
        (letI := ((h.comp x).comp (R).val).toRingHom.toAlgebra
         LocalLift j C) := by
  let v := Lie.vectorPoints G L (toralVector p ξ +
    Kostant.extend L (Lie.targetMapLinear xp k (gaEpsilon k)))
  obtain ⟨C, _, _, h, hff, g, hg⟩ := exists_faithfullyFlat_regular_conjugator hc hb hχ hε v hr
  refine ⟨C, inferInstance, inferInstance, h, hff, localLift_of_toral j (h.comp x) ?_⟩
  intro B U _ _ _ _ a f hf hu
  let t := f.comp a
  let y := a.comp (h.comp x)
  obtain ⟨w, hw⟩ := ToralStabilizer.root_unit p (x := f.comp y) hu r
  let c : U := -((w⁻¹ : Uˣ) : U)
  have hd : f (y (toralLinear k (p.rootDatum.root r))) * c = -1 := by
    change (f.comp y) _ * -((w⁻¹ : Uˣ) : U) = -1
    rw [← hw, mul_neg, Units.mul_inv]
  have hh := hξ.map (t.comp h)
  refine canLift_of_conjugator hj hc (r := r) hp y f hf hu (ξ := lieKernelMap p.torus.toGrp (t.comp h) ξ)
    hh (c := c) hd (Lie.affineMap G a g) ?_
  have he := transport (p := p) (b := b) (χ := χ) (ε := ε) (v := v) (g := g) (h := h) hg t
  unfold v at he
  rw [map_translate hp hξ (t.comp h) (c := c) hd] at he
  have he' := toral_conjugator hb hχ hh (g := Lie.affineMap G t g) (u := point xp c) he
  rw [Lie.affineMap_comp G a f] at he'
  exact he'

end Langlands.Ngo.Cameral.Wall
