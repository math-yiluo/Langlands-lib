import Langlands.Stabilization.Local.WeightedPadic.PrimitiveSymmetry
import Langlands.Stabilization.Local.WeightedPadic.EllipticLeviProof
import Langlands.GroupScheme.Rational.PositiveLeviCentralizer

/-! # A smaller measured Levi from a fixed cocharacter of the support -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.Local.WeightedPadic.Generation.Support
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

open Langlands.AlgebraicGeometry.PointTopology TraceFormula.Local.ConstantTerm
open TraceCriterion.EllipticRealization
open private Presentation Presentation.mk Presentation.chart modulus_local measured from
  Langlands.Stabilization.Local.WeightedPadic.EllipticLeviProof

universe u
variable {F : Type} [Field F]
local notation "𝕊" => Spec (CommRingCat.of F)
variable {G : GroupScheme (Spec (CommRingCat.of F))} {α : G ≅ G}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem fixed_levi (hG : IsConnectedReductive G) (g : rationalPoints G)
    (χ : (Gm 𝕊).toGrp ⟶ G) (hχ : χ ≫ (adjointAt α g).hom = χ) :
    ∃ A : MW.LeviSpace α, A.origin.z = g ∧ (Dynamic.parabolic χ).IsRepresentedBy A.i ∧
      SubgroupFunctor.range A.m = Dynamic.centralizer χ := by
  obtain ⟨P, hp, hm⟩ := MW.ParabolicPair.exists_of_cocharacter hG χ
  have hn : g ∈ P.leviPoints α (Over.mk (𝟙 _)) := by
    unfold MW.ParabolicPair.leviPoints MW.ParabolicPair.parabolicPoints
    rw [hp.2, hm]
    apply MW.ParabolicPair.normalizes_of_fixed
    intro V b t
    have he := congrArg (fun f : (Gm 𝕊).toGrp ⟶ G => t ≫ f.hom.hom) hχ
    have hb := constantPoint_naturality G g b
    rw [constantPoint_self] at hb
    rw [hb]
    change t ≫ (χ ≫ (adjointAt α g).hom).hom.hom = _ at he
    simp only [adjointAt, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc] at he
    rw [comp_innerIso_hom] at he
    exact he
  obtain ⟨o, ho⟩ := (P.origin_iff g).mp hn
  exact ⟨⟨P,o⟩,ho,hp,hm⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

section Realization
variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

private theorem coordinates (A : MW.LeviSpace α) [IsAffine A.M.X.left]
    [LocallyOfFiniteType A.M.X.hom] (χ : (Gm 𝕊).toGrp ⟶ G)
    (hp : (Dynamic.parabolic χ).IsRepresentedBy A.i)
    (hm : SubgroupFunctor.range A.m = Dynamic.centralizer χ)
    (hχ : χ ≫ (adjointAt α A.origin.z).hom = χ) (hα : FiniteGeometricOuterOrder α)
    (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure]
    (dm : Measure (rationalPoints A.M)) [dm.IsHaarMeasure] :
    ∃ L : LeviCoordinates α A.origin.actM, L.z = A.origin.z ∧
      SubgroupFunctor.range L.incl = Dynamic.parabolic χ ∧
      L.levi ≫ L.incl = A.m ∧ L.chart.Iwasawa dg dm := by
  have := A.reductive.isAffineHom
  obtain ⟨U, r, hr, hmul⟩ := A.levi.exists_unipotentRadical
  have hru := hr.1.isClosedSubgroup.comp A.parabolic.isClosedSubgroup
  have : IsClosedImmersion (r ≫ A.i).hom.hom.left := hru
  have : IsAffineHom U.X.hom := by rw [← Over.w (r ≫ A.i).hom.hom]; infer_instance
  have : LocallyOfFiniteType U.X.hom := by rw [← Over.w (r ≫ A.i).hom.hom]; infer_instance
  have hu : (Dynamic.unipotent χ).IsRepresentedBy (r ≫ A.i) :=
    ⟨Over.mono_of_mono_left _, Dynamic.range_comp_radical_eq_unipotent_of_reductive
      A.reductive χ A.i hp r hr.1⟩
  let e (y : rationalPoints A.M) := adjointAt α (rationalPoints.map A.m y * A.origin.z)
  have he (y : rationalPoints A.M) : χ ≫ (e y).hom = χ := by
    have hc : rationalPoints.map A.m y ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
      rw [← hm]
      exact ⟨y, rfl⟩
    change χ ≫ α.hom ≫ (G.innerIso _).hom = χ
    rw [innerIso_mul_hom, ← Category.assoc α.hom, ← Category.assoc χ]
    exact (congrArg (fun f => f ≫ (G.innerIso (rationalPoints.map A.m y)).hom) hχ).trans
      (Dynamic.comp_innerIso_hom_eq_of_mem_centralizer χ hc)
  obtain ⟨_, _, _, K, hi, hν, hk, hpk⟩ :=
    HarishChandraSchwartz.rationalIwasawaCompactExistence F G A.reductive
  have hk' := HarishChandraSchwartz.isIwasawaPair_dynamicParabolic_of_minimal
    A.reductive hi hν hpk χ
  rw [SubgroupFunctor.rationalPoints_eq_range hp] at hk'
  have htwist : A.origin.actM.hom ≫ A.l ≫ A.i = A.m ≫ (adjointAt α A.origin.z).hom := by
    rw [← Category.assoc, A.origin.restrictM, Category.assoc, A.origin.restrictP,
      MW.ParabolicPair.m, Category.assoc]
  let D : Presentation α A.origin.actM := Presentation.mk A.P U A.i A.l r A.parabolic A.levi hr hmul
    A.origin.z htwist (fun y => Dynamic.unipotentAutomorphism hu (e y) (he y))
    (fun y => Dynamic.unipotentAutomorphism_hom_comp hu (e y) (he y)) K.toSubgroup hk (by
    intro g
    obtain ⟨_, ⟨x, rfl⟩, k, hk₁, hg⟩ := hk' g
    refine ⟨leviComponent A.l r x, radicalComponent A.l r x, k, hk₁, ?_⟩
    have h := congrArg (rationalPoints.map A.i) (leviComponent_mul_radicalComponent A.l r x)
    rw [map_mul] at h
    rw [hg, ← h]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc])
  let C := Presentation.chart D
  obtain ⟨_, ⟨du, hu', dk, hk'', rfl⟩, h⟩ := C.exists_productHaar dg dm
  let B := C.parabolicChart (modulus_local A.levi.isConnectedReductive C) du dk
  refine ⟨{ reductive := A.reductive, finiteOrder := hα, leviOrder := A.outerOrder hα,
            P := A.P, U := U, incl := A.i, levi := A.l, radical := r,
            parabolic := A.parabolic, rational := A.levi, unipotent := hr,
            decomposition := hmul, z := A.origin.z, twist := htwist,
            chart := B, points := fun _ => rfl, origin := fun _ => rfl, range := rfl,
            action := fun y => Dynamic.unipotentAutomorphism hu (e y) (he y),
            square := fun y => Dynamic.unipotentAutomorphism_hom_comp hu (e y) (he y) },
            rfl, hp.2, rfl, ?_⟩
  unfold IwasawaChart.IsIwasawaMeasure IwasawaChart.iwasawaMap at h
  simp only [mul_assoc] at h
  exact h

end Realization

variable [CharZero F] (X : SourceSpace F)

/-- Realize a prescribed invariant cocharacter by a measured twisted Levi
with its actual dynamic parabolic and centralizer. -/
theorem measured_levi (g : rationalPoints X.G) (χ : (Gm 𝕊).toGrp ⟶ X.G)
    (hχ : χ ≫ (adjointAt X.α g).hom = χ) :
    ∃ (Y : SourceSpace F) (L : SourceLevi X Y), L.L.z = g ∧
      SubgroupFunctor.range L.L.incl = Dynamic.parabolic χ ∧
      SubgroupFunctor.range (L.L.levi ≫ L.L.incl) = Dynamic.centralizer χ := by
  obtain ⟨A,hz,hp,hm⟩ := fixed_levi X.D.reductive g χ hχ
  have := A.levi.isConnectedReductive.isAffineHom
  have := A.levi.isConnectedReductive.smooth
  have : IsAffine A.M.X.left := isAffine_of_isAffineHom A.M.X.hom
  obtain ⟨L,hL,hP,hM,hi⟩ := coordinates A χ hp hm (by rw [hz]; exact hχ)
    X.D.finiteOrder X.D.dg Measure.haar
  obtain ⟨D,d,hD⟩ := measured X L hi
  let Y : SourceSpace F := { G := A.M, α := A.origin.actM, D := D, d := d }
  exact ⟨Y,⟨L,hD⟩,hL.trans hz,hP,by rw [hM,hm]⟩

omit [CharZero F] in
private theorem dim_lt (χ : (Gm 𝕊).toGrp ⟶ X.G) (hn : ¬ IsCentral χ)
    {Y : SourceSpace F} (L : SourceLevi X Y)
    (hm : SubgroupFunctor.range (L.L.levi ≫ L.L.incl) = Dynamic.centralizer χ) :
    Lie.dimension Y.G < Lie.dimension X.G := by
  have := X.D.reductive.smooth
  have := X.D.reductive.connectedSpace
  have := Y.D.reductive.smooth
  let j := L.L.levi ≫ L.L.incl
  apply Lie.dimension_lt_of_proper_closedSubgroup j
    (L.L.rational.isClosedSubgroup.comp L.L.parabolic.isClosedSubgroup)
  intro hj
  have : IsIso j.hom.hom := (Grp.forget (Over 𝕊)).map_isIso j
  apply hn
  rw [← torusCentralizer_gm_eq_dynamicCentralizer] at hm
  intro U x V a y
  have hy : y ∈ (torusCentralizer χ).carrier V := by
    rw [← hm]
    refine ⟨y ≫ inv j.hom.hom,?_⟩
    change (y ≫ inv j.hom.hom) ≫ j.hom.hom = y
    simp
  simpa only [Category.id_comp, Category.assoc] using (hy V (𝟙 _) (a ≫ x)).symm

/-- An intermediate measured Levi containing the inducing Levi, all ordinary
stabilizers, and a twisted transport at the chosen origin. -/
def Confines (P : ParabolicDatum X.G) (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M))
    {Y : SourceSpace F} (L : SourceLevi X Y) : Prop :=
  SubgroupFunctor.range (P.l ≫ P.p) ≤ SubgroupFunctor.range (L.L.levi ≫ L.L.incl) ∧
  (∀ (g : rationalPoints X.G) (β : P.M ≅ P.M) (T : σ ≃ₗ[ℂ] σ),
    β.hom ≫ P.l ≫ P.p = (P.l ≫ P.p) ≫ (X.G.innerIso g).hom →
    (∀ m v, σ.representation (rationalPoints.map β.hom m) (T v) = T (σ.representation m v)) →
    g ∈ pointImage (L.L.levi ≫ L.L.incl)) ∧
  ∃ (β : P.M ≅ P.M) (T : σ ≃ₗ[ℂ] σ),
    β.hom ≫ P.l ≫ P.p = (P.l ≫ P.p) ≫ (adjointAt X.α L.L.z).hom ∧
    ∀ m v, σ.representation (rationalPoints.map β.hom m) (T v) =
      (X.D.ω (rationalPoints.map (P.l ≫ P.p) m) : ℂ) • T (σ.representation m v)

/-- If rigidity fails, the stabilizers and twisted transport of the discrete
support are realized inside a measured twisted Levi of smaller dimension. -/
theorem smaller_levi (hω : AdmissibleCharacter X) (τ : TemperedOmega.{u} X)
    (hi : τ.π.IsIrreducible) (P : ParabolicDatum X.G)
    (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)) (hs : Discrete σ) (ho : Occurs τ P σ)
    (hr : ¬ Rigid X P σ) :
    ∃ (Y : SourceSpace F) (L : SourceLevi X Y), Lie.dimension Y.G < Lie.dimension X.G ∧
      Confines X P σ L := by
  have hf := mt (And.intro (twisted_symmetry X P hω τ hi σ hs ho)) hr
  obtain ⟨ν,hν⟩ := not_forall.mp hf
  obtain ⟨hc,hν⟩ := Classical.not_imp.mp hν
  obtain ⟨hfix,hn⟩ := Classical.not_imp.mp hν
  let χ := ν ≫ P.l ≫ P.p
  have hχ (β : P.M ≅ P.M) (hβ : β ∈ symmetries X P σ) (e : X.G ≅ X.G)
      (h : β.hom ≫ P.l ≫ P.p = (P.l ≫ P.p) ≫ e.hom) : χ ≫ e.hom = χ := by
    unfold χ
    rw [Category.assoc, ← h, ← Category.assoc, hfix β hβ]
  obtain ⟨g,β,T,h,hT⟩ := twisted_transport X P hω τ hi σ hs ho
  obtain ⟨Y,L,hg,_,hm⟩ := measured_levi X g χ
    (hχ β ⟨g,T,Or.inr ⟨h,hT⟩⟩ _ h)
  refine ⟨Y,L,dim_lt X χ hn L hm,?_,?_,β,T,by rw [hg]; exact h,hT⟩
  · rw [hm, ← torusCentralizer_gm_eq_dynamicCentralizer]
    exact IsCentral.range_le_torusCentralizer_comp ν hc _
  · intro x b t hb ht
    rw [pointImage_eq_range_carrier,hm]
    exact Dynamic.mem_centralizer_of_comp_innerIso_hom_eq χ
      (hχ b ⟨x,t,Or.inl ⟨hb,ht⟩⟩ _ hb)

end Langlands.Stabilization.Local.WeightedPadic.Generation.Support
