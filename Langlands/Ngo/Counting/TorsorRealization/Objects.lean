import Langlands.Ngo.Counting.TorsorRealization.Finite
import Langlands.Ngo.Counting.TorsorRealization.Graphs
import Langlands.Ngo.Counting.TorsorRealization.Families

/-! # Realization of a twisted geometric point -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.PresheafTorsor
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Counting.Realization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open GaloisPoint Langlands.ProfiniteCohomology

variable {k : Type u} [Field k] {G : CommGroupScheme (Spec (CommRingCat.of k))}
  {X : Over (Spec (CommRingCat.of k))}

local notation "Ω" => AlgebraicClosure k
local notation "Δ" => Gal(AlgebraicClosure k/k)

variable [a : SchemeAction G.toGrp X]

section

variable (E : IntermediateField k (AlgebraicClosure k)) [FiniteDimensional k E] [IsGalois k E]
local notation "U" => ringTest k E
local notation "π" => ringTestMap k E.val

omit [FiniteDimensional k E] in
/-- Compatibility of a section over a finite extension with geometric twists. -/
theorem pull_twist (A : QuotientObject G.toGrp X) (x : A.P.F.obj (op U)) (g : Δ) :
    π ≫ (A.P.action.cocycle x).toFun (𝟙 _) (ringTestMap k (AlgEquiv.restrictNormalHom E g).toAlgHom) =
      sectionTwist k G A (A.P.F.map (π).op x) g := by
  rw [← Cocycle.naturality, Category.comp_id, restrict_square]
  simp only [sectionTwist, PresheafTorsor.Action.cocycle, op_comp, Functor.map_comp_apply]

omit [FiniteDimensional k E] [IsGalois k E] in
theorem pull_point (A : QuotientObject G.toGrp X) (x : A.P.F.obj (op U)) :
    π ≫ (A.a.app _ x).down = sectionPoint k G A (A.P.F.map (π).op x) :=
  congrArg ULift.down (NatTrans.naturality_apply A.a (π).op x).symm

/-- The action equation can be checked on the Galois graphs. -/
theorem point_equation (ξ : Cocycle G.toGrp U) (p : U ⟶ X)
    (h : ∀ σ : Gal(E/k), ξ.toFun (𝟙 _) (ringTestMap k σ.toAlgHom) •
      (ringTestMap k σ.toAlgHom ≫ p) = p)
    {V : Over (Spec (CommRingCat.of k))} (s t : V ⟶ U) :
    ξ.toFun s t • (t ≫ p) = s ≫ p := by
  have he : ξ.toFun (fst U U) (snd U U) • (snd U U ≫ p) = fst U U ≫ p := by
    apply Cocycle.galoisPair_ext
    intro σ
    rw [ModObj.comp_smul, ← ξ.naturality, Cocycle.galoisPair_fst, Cocycle.galoisPair_snd,
      Cocycle.galoisPair_fst_assoc, Cocycle.galoisPair_snd_assoc, h]
  have hp := congrArg (fun f => lift s t ≫ f) he
  simpa only [ModObj.comp_smul, ← ξ.naturality, lift_fst, lift_snd,
    lift_fst_assoc, lift_snd_assoc] using hp

end

variable [Finite k] [IsSmoothRep (pointModule k G)]

/-- Construct an fppf quotient object with the specified point and twist. -/
theorem realize_geometric (m : RingPoint k X Ω) (z : pointCocycles k G)
    (hm : letI := geometricAction k G a
          ∀ g, cocycleValue k G z g • RingPoint.coefficientEquiv X g m = m) :
    ∃ (A : QuotientObject G.toGrp X) (x : GeoSection k G A),
      sectionPoint k G A x = m ∧ ∀ g, sectionTwist k G A x g = cocycleValue k G z g := by
  obtain ⟨E, hE, hgal, p, c, hp, hc⟩ := finite_data m z hm
  obtain ⟨hf, hfp, hs⟩ := cover_field E
  have := epi_geom E
  let ρ : Δ →* Gal(E/k) := AlgEquiv.restrictNormalHom E
  have surj : Function.Surjective ρ := AlgEquiv.restrictNormalHom_surjective Ω
  have hmul (σ τ : Gal(E/k)) : c (σ * τ) = c σ * (ringTestMap k σ.toAlgHom ≫ c τ) := by
    obtain ⟨g, rfl⟩ := surj σ
    obtain ⟨t, rfl⟩ := surj τ
    apply (cancel_epi (ringTestMap k E.val)).mp
    rw [← map_mul, MonObj.comp_mul, ← Category.assoc, restrict_square E, Category.assoc,
      hc, hc, hc, value_mul]
    rfl
  obtain ⟨ξ, hξ⟩ := exists_cocycle (G := G.toGrp) c hmul
  have hact (σ : Gal(E/k)) : ξ.toFun (𝟙 _) (ringTestMap k σ.toAlgHom) •
      (ringTestMap k σ.toAlgHom ≫ p) = p := by
    obtain ⟨g, rfl⟩ := surj σ
    apply (cancel_epi (ringTestMap k E.val)).mp
    rw [hξ, ModObj.comp_smul, ← Category.assoc, restrict_square E, Category.assoc, hc, hp]
    exact hm g
  obtain ⟨A, x, hx, ht⟩ := realize ξ p (point_equation E ξ p hact)
  refine ⟨A, A.P.F.map (ringTestMap k E.val).op x, ?_, ?_⟩
  · rw [← pull_point E A x, hx, hp]
  · intro g
    rw [← pull_twist E A x, ← hc g, ← hξ]
    congr 1
    exact (A.P.action.eq_diff (ht _ _)).symm

end Langlands.Ngo.Counting.Realization
