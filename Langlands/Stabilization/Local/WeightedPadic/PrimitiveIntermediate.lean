import Langlands.Stabilization.Local.WeightedPadic.PrimitiveAssociation
import Langlands.Stabilization.Local.WeightedPadic.PrimitiveDescent
import Langlands.Representation.Exponents.LeviInductionStages
import Langlands.Representation.Smooth.FiniteExactEuler
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # Intermediate discrete data and the double coset of a contributing piece -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation.Support
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarishChandraSchwartz
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open SmoothRep

private theorem common {G : Type} [Group G] [TopologicalSpace G]
    {A B : SmoothRep.{0,0,u} ℂ G} (hf : A.HasFiniteLength)
    (sa : Representation.IsSemisimpleRepresentation A.representation)
    (sb : Representation.IsSemisimpleRepresentation B.representation)
    (f : B.representation.IntertwiningMap A.representation) (hne : f ≠ 0) :
    ∃ D : SmoothRep.{0,0,u} ℂ G, D.IsIrreducible ∧ IsSubrepresentation D A ∧
      IsSubrepresentation D B := by
  let g : B ⟶ A := ofHom f
  have him : (SmoothRep.image g).HasFiniteLength :=
    IrreducibleGrothendieckProof.subrepresentation_hasFiniteLength hf _
  have : Nontrivial (SmoothRep.image g) := by
    by_contra! h
    apply hne
    ext x
    exact congrArg (fun v => hom (imageι g) v) (Subsingleton.elim
      (hom (FiniteExactEuler.toImage g) x) (0 : SmoothRep.image g))
  obtain ⟨D,hd,hD⟩ := exists_irreducible_subquotient _ him
  obtain ⟨S⟩ := summand_of_subquotient (semisimple_sub sa (imageι g) (subtype_injective _ _)) hD
  obtain ⟨T⟩ := summand_of_subquotient sb (D := SmoothRep.image g)
    (isSubquotient_iff_exists.mpr ⟨B,𝟙 B,FiniteExactEuler.toImage g,Function.injective_id,
      FiniteExactEuler.toImage_surjective g⟩)
  exact ⟨D,hd,⟨S.i ≫ imageι g,(subtype_injective _ _).comp S.leftInv.injective⟩,
    ⟨S.i ≫ T.i,T.leftInv.injective.comp S.leftInv.injective⟩⟩

variable {X Y : SourceSpace F} {P : ParabolicDatum X.G} {L : SourceLevi X Y}

/-- A parabolic of the intermediate Levi with a specified identification of its Levi
with the original inducing group. -/
structure Intermediate (P : ParabolicDatum X.G) (L : SourceLevi X Y) where
  S : ParabolicDatum Y.G
  e : S.M ≅ P.M

namespace Intermediate
variable (A B : Intermediate P L) (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M))

/-- The embedding into the ambient group agrees after conjugating by `z`. -/
def OverPoint (z : rationalPoints X.G) : Prop :=
  A.e.hom ≫ P.l ≫ P.p = A.S.l ≫ A.S.p ≫ (L.L.levi ≫ L.L.incl) ≫ (X.G.innerIso z).hom

abbrev coeff := pullback (ambientIsoPointsEquiv A.e) σ
abbrev rep := (induction Y A.S).obj (A.coeff σ)

theorem discrete (hs : Discrete σ) : Discrete (A.coeff σ) :=
  hs.pullback (ambientIsoPointsEquiv A.e)

theorem properties (hs : Discrete σ) : Induced Y (A.rep σ) :=
  induced_discrete Y A.S _ (A.discrete σ hs)

theorem base (hA : A.OverPoint 1) :
    A.e.hom ≫ P.l ≫ P.p = A.S.l ≫ A.S.p ≫ L.L.levi ≫ L.L.incl := by
  simpa only [OverPoint,innerIso_one_hom,Category.comp_id] using hA

set_option maxHeartbeats 2000000 in
/-- Changing parabolic and then inducing in stages, for data over the identity. -/
theorem stages (hs : Discrete σ) (hA : A.OverPoint 1) :
    Nonempty ((induction X P).obj σ ≅ (induce L).obj (A.rep σ)) := by
  let D := LeviParabolicExtensionDatum.ofExtension X.D.reductive L.L.incl L.L.levi L.L.radical
    L.L.parabolic L.L.rational L.L.unipotent L.L.decomposition A.S.p A.S.l A.S.r A.S.hp
    A.S.hl A.S.hr A.S.hmul
  let Q : ParabolicDatum X.G := ⟨D.R,A.S.M,D.W,D.pR,D.nR,D.rR,D.hpR,D.hnR,D.hrR,D.hmulR⟩
  have he : A.e.hom ≫ P.l ≫ P.p = Q.l ≫ Q.p ≫ (X.G.innerIso 1).hom := by
    rw [innerIso_one_hom,Category.comp_id,A.base hA]
    exact D.levi_comp.symm
  obtain ⟨E⟩ := conjugate_iso X Q (A.coeff σ) P σ (A.discrete σ hs) 1 A.e he
    (LinearEquiv.refl ℂ σ) (fun _ _ => rfl)
  obtain ⟨J⟩ := LeviParabolicExtensionDatum.leviInduction_iso.{0,u} X.D.reductive
    L.L.incl L.L.levi L.L.radical L.L.parabolic L.L.rational L.L.unipotent L.L.decomposition
    A.S.p A.S.l A.S.r A.S.hp A.S.hl A.S.hr A.S.hmul D
  exact ⟨E.symm ≪≫ J.app (A.coeff σ)⟩

private theorem stabilizes (hA : A.OverPoint 1) {z : rationalPoints X.G} (hB : B.OverPoint z)
    (g : rationalPoints Y.G) (φ : A.S.M ≅ B.S.M)
    (hφ : φ.hom ≫ B.S.l ≫ B.S.p = A.S.l ≫ A.S.p ≫ (Y.G.innerIso g).hom) :
    (A.e.symm ≪≫ φ ≪≫ B.e).hom ≫ P.l ≫ P.p = (P.l ≫ P.p) ≫
      (X.G.innerIso (z * rationalPoints.map (L.L.levi ≫ L.L.incl) g)).hom := by
  apply (cancel_epi A.e.hom).mp
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc]
  have h₁ := A.base hA
  have h₂ := innerIso_hom_comp (L.L.levi ≫ L.L.incl) g
  rw [show B.e.hom ≫ P.l ≫ P.p = _ from hB, reassoc_of% hφ, reassoc_of% h₁,innerIso_mul_hom]
  simpa only [Category.assoc, rationalPoints.map_apply] using
    congrArg (fun f => A.S.l ≫ A.S.p ≫ f ≫ (X.G.innerIso z).hom) h₂

private theorem twisted_coeff (φ : A.S.M ≅ B.S.M)
    (T : A.coeff σ ≃ₗ[ℂ] B.coeff σ)
    (hT : ∀ m v, T ((A.coeff σ).representation m v) =
      (B.coeff σ).representation (rationalPoints.map φ.hom m) (T v)) :
    ∀ m v, σ.representation (rationalPoints.map (A.e.symm ≪≫ φ ≪≫ B.e).hom m) (T v) =
      T (σ.representation m v) := by
  intro m v
  obtain ⟨x,rfl⟩ := (ambientIsoPointsEquiv A.e).surjective m
  change σ.representation (rationalPoints.map (A.e.symm ≪≫ φ ≪≫ B.e).hom
    (rationalPoints.map A.e.hom x)) (T v) = _
  rw [← pointMap_comp_apply,Iso.trans_hom,Iso.symm_hom,Iso.hom_inv_id_assoc,
    Iso.trans_hom,pointMap_comp_apply]
  exact (hT x v).symm

/-- A nonzero map into the base induction forces the conjugating point into the
intermediate Levi and gives an isomorphism of the two intermediate inductions. -/
theorem compare (hs : Discrete σ) (hL : Confines X P σ L) (hA : A.OverPoint 1)
    {z : rationalPoints X.G} (hB : B.OverPoint z)
    (f : (B.rep σ).representation.IntertwiningMap (A.rep σ).representation) (hne : f ≠ 0) :
    z ∈ pointImage (L.L.levi ≫ L.L.incl) ∧ Nonempty (A.rep σ ≅ B.rep σ) := by
  obtain ⟨π,hπ,⟨i,hi⟩,⟨j,hj⟩⟩ := common (A.properties σ hs).finite
    (A.properties σ hs).semisimple (B.properties σ hs).semisimple f hne
  have ha := A.discrete σ hs
  have hb := B.discrete σ hs
  obtain ⟨g,φ,hφ,T,hT⟩ := temperedIrreducibleDiscreteSeriesUniqueness F Y.G Y.D.reductive π hπ
    A.S.P A.S.M A.S.U A.S.p A.S.l A.S.r A.S.hp A.S.hl A.S.hr A.S.hmul
      (A.coeff σ) ha.1 ha.2 ⟨hom i,hi⟩
    B.S.P B.S.M B.S.U B.S.p B.S.l B.S.r B.S.hp B.S.hl B.S.hr B.S.hmul
      (B.coeff σ) hb.1 hb.2 ⟨hom j,hj⟩
  have hz := hL.2.1 _ _ T (A.stabilizes B hA hB g φ hφ) (A.twisted_coeff B σ φ T hT)
  refine ⟨?_,conjugate_iso Y A.S (A.coeff σ) B.S (B.coeff σ) ha g φ hφ T hT⟩
  exact ((pointImage (L.L.levi ≫ L.L.incl)).mul_mem_cancel_right ⟨g,rfl⟩).mp hz

end Intermediate
end Langlands.Stabilization.Local.WeightedPadic.Generation.Support
