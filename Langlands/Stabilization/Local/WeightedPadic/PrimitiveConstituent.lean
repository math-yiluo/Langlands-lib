import Langlands.Stabilization.Local.WeightedPadic.PrimitiveFullness
import Langlands.GroupScheme.Rational.ParabolicLeviIntersectionReduction
import Langlands.GroupScheme.Dynamic.Functoriality

/-! # Descending an irreducible constituent to the intermediate Levi -/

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
variable {X Y : SourceSpace F} {P : ParabolicDatum X.G} {L : SourceLevi X Y}

/-- The original Levi, contained in the measured Levi, occurs as a Levi there. -/
theorem exists_intermediate (h : SubgroupFunctor.range (P.l ≫ P.p) ≤
    SubgroupFunctor.range (L.L.levi ≫ L.L.incl)) :
    ∃ A : Intermediate P L, A.OverPoint 1 := by
  obtain ⟨χ,-,hm⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    parabolicDynamic dynamicGeometricUnipotentRadical X.D.reductive P.hp P.hl
  let j := L.L.levi ≫ L.L.incl
  have hj : IsClosedSubgroup j := L.L.rational.isClosedSubgroup.comp L.L.parabolic.isClosedSubgroup
  have : Mono j.hom.hom := hj.mono_overHom
  have hc : SubgroupFunctor.range χ ≤ SubgroupFunctor.range j := by
    apply le_trans _ h
    rw [hm]
    exact Dynamic.range_le_centralizer χ
  let ν := hj.isRepresentedBy_range.liftOfLE χ hc
  have hv : ν ≫ j = χ := hj.isRepresentedBy_range.liftOfLE_comp χ hc
  obtain ⟨Q,-,hQ⟩ := MW.ParabolicPair.exists_of_cocharacter Y.D.reductive ν
  rw [Dynamic.centralizer_eq_comap_of_mono ν j,hv,← hm] at hQ
  have he := RepresentedParabolicLeviIntersection.range_comp_eq_inf_of_range_eq_comap Q.m j hQ
  have hrange : SubgroupFunctor.range (Q.m ≫ j) = SubgroupFunctor.range (P.l ≫ P.p) := by
    rw [he]
    exact SubgroupFunctor.ext fun T => inf_eq_right.mpr (h T)
  have hs : (SubgroupFunctor.range (P.l ≫ P.p)).IsRepresentedBy (Q.m ≫ j) :=
    ⟨((Q.levi.isClosedSubgroup.comp Q.parabolic.isClosedSubgroup).comp hj).mono_overHom,hrange⟩
  have hp := (P.hl.isClosedSubgroup.comp P.hp.isClosedSubgroup).isRepresentedBy_range
  obtain ⟨U,r,hr,hmu⟩ := Q.levi.exists_unipotentRadical
  let S : ParabolicDatum Y.G := ⟨Q.P,Q.M,U,Q.i,Q.l,r,Q.parabolic,Q.levi,hr,hmu⟩
  refine ⟨⟨S,hs.isoOfIsRepresentedBy hp⟩,?_⟩
  simpa only [Intermediate.OverPoint,innerIso_one_hom,Category.comp_id,S,j,MW.ParabolicPair.m,
    Category.assoc] using hs.isoOfIsRepresentedBy_hom_comp hp

/-- A constituent on the intermediate group with a chosen splitting in the
intermediate induction and a realization of the original representation. -/
structure Constituent (τ : TemperedOmega.{u} X) (A : Intermediate P L)
    (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)) where
  ρ : SmoothRep.{0,0,u} ℂ (rationalPoints Y.G)
  summand : Summand ρ (A.rep σ)
  iso : τ.π ≅ (induce L).obj ρ

theorem Intermediate.constituent (A : Intermediate P L) (τ : TemperedOmega.{u} X)
    (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)) (hs : Discrete σ) (ho : Occurs τ P σ)
    (hL : Confines X P σ L) (hA : A.OverPoint 1) : Nonempty (Constituent τ A σ) := by
  obtain ⟨i,hi⟩ := ho
  obtain ⟨r,hr⟩ := split_injection (B := τ.π) (induced_discrete X P σ hs).semisimple (ofHom i) hi
  obtain ⟨E⟩ := A.stages σ hs hA
  have := faithful_induce.{u} L
  obtain ⟨ρ,⟨S⟩,⟨e⟩⟩ := (A.full σ hs hL hA).descend (D := τ.π)
    ⟨ofHom i ≫ E.hom,E.inv ≫ r,by rw [Category.assoc,E.hom_inv_id_assoc,hr]⟩
  exact ⟨ρ,S,e⟩

namespace Constituent
variable {τ : TemperedOmega.{u} X} {A : Intermediate P L}
  {σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)} (D : Constituent τ A σ)

theorem irreducible (ht : τ.π.IsIrreducible) : D.ρ.IsIrreducible :=
  irreducible_of_induce L D.ρ ((Langlands.isIrreducible_iff_of_equiv (equivOfIso D.iso)).mp ht)

theorem tempered (hs : Discrete σ) : IsNormalizedExponentTempered Y.D.reductive D.ρ :=
  (A.properties σ hs).tempered.of_injective_intertwining (hom D.summand.i) D.summand.leftInv.injective

theorem unitary (hs : Discrete σ) : IsUnitarizable D.ρ.representation := by
  obtain ⟨b⟩ := (A.properties σ hs).unitary
  exact ⟨b.comap (hom D.summand.i) D.summand.leftInv.injective⟩

end Constituent
end Langlands.Stabilization.Local.WeightedPadic.Generation.Support
