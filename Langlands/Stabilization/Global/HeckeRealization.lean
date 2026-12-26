import Langlands.Stabilization.Global.HeckeDisplayed

/-! # Radius distributions and level expansions from the discrete model -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeOrigin HeckeDisplayed HeckeRegroup
universe v w

namespace HeckeRealization

section Regroup
variable {A B : Type*} (p : A → B)

theorem total (x : A →₀ ℂ) (l : ℂ) (h : HasSum (fun a => x a) l) :
    (x.mapDomain p).sum (fun _ z => z) = l := by
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum]
  exact (hasSum_sum_of_ne_finset_zero (s := x.support)
    (f := fun a => x a) (fun a ha => Finsupp.notMem_support_iff.mp ha)).unique h

theorem eigen (x y : A →₀ ℂ) (m : B → ℂ) (h : ∀ a, y a = m (p a) * x a) (b : B) :
    y.mapDomain p b = m b * x.mapDomain p b := by
  have sub : y.support ⊆ x.support := by
    intro a ha
    rw [Finsupp.mem_support_iff, h] at ha
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul ha)
  rw [Finsupp.mapDomain_apply, Finsupp.sum_of_support_subset _ sub _ (by simp),
    Finsupp.mapDomain_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h, Finsupp.single_apply, Finsupp.single_apply]
  by_cases he : p a = b <;> simp [he]

end Regroup

variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {T : AdelicTwist F X.G} {K : AdelicLevels F X.G}
  {ram : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} T K ram I} {d : I → ℂ}
  {V : Finset (FinitePlace F)} (e : X.D.space → T.Test) (N : AdelicSpectralNorms T)
  (U : Display (X := X) S d V) (t : ℝ) (L : X.D.space →ₗ[ℂ] ℂ)

def family (a : index N U t) : X.U.CAAt X.D V := U.family (pair N U t a)

/-- Add the traces at all pairs giving the same compatible family. -/
theorem expands (D : ∀ V, X.V ⊆ V → Display (X := X) S d V)
    (h : ∀ (V) (hV : X.V ⊆ V), ∃ Q, AtShell e N (D V hV) t L Q) :
    ∃ R : X.U.LevelParts X.D, ExpandsAt X.V L R ∧
      ∀ (V) (hV : X.V ⊆ V), ∃ Q, AtShell e N (D V hV) t L Q ∧
        ∀ f, R V f = (Q f).mapDomain (family N (D V hV) t) := by
  choose Q hQ using h
  let R : X.U.LevelParts X.D := fun V => if hV : X.V ⊆ V then
    (Finsupp.lmapDomain ℂ ℂ (family N (D V hV) t)).comp (Q V hV) else 0
  have hR (V) (hV : X.V ⊆ V) (f) : R V f = (Q V hV f).mapDomain (family N (D V hV) t) := by
    dsimp [R]
    rw [dite_eq_left hV]
    rfl
  refine ⟨R, ⟨X.good, ?_, ?_, ?_⟩, fun V hV => ⟨_, hQ V hV, hR V hV⟩⟩
  · intro V hV f
    rw [hR V hV]
    exact total _ _ _ ((hQ V hV).total f)
  · intro V hV b
    obtain ⟨s, hs⟩ := (hQ V hV).bound b
    refine ⟨s.image (family N (D V hV) t), fun f hf => ?_⟩
    rw [hR V hV]
    exact Finsupp.mapDomain_support.trans (Finset.image_mono _ (hs f hf))
  · intro V hV f h
    obtain ⟨g, hg, he⟩ := (hQ V hV).eigen f h
    refine ⟨g, hg, fun c => ?_⟩
    rw [hR V hV, hR V hV]
    exact eigen _ _ _ (fun a : X.U.CAAt X.D V => transform h a.val) he c

section Bounds
variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] {κ : Type}
  (H : HeckeLevi X A κ) (J : HeckeJoint X V)

/-- The two separate estimates required for splitting the selected traces. -/
structure Bounds : Prop where
  main : ∀ f : X.Level V, AbsoluteTraces (fun (a : J.labels) p =>
    operatorTrace (mainOp a.val X.U.K V H.B (H.test (includeLevel f)) p))
  proper : ∀ (f : X.Level V) j, AbsoluteTraces (fun (a : J.labels) p =>
    operatorTrace ((piDisc a.val X.U.K V H.B (H.terms V) (H.test (includeLevel f)) p).proper j))

end Bounds

variable (C : X.TestChart T K) (M : AdelicDiscreteModel T)
  (r : Label F X.G M.induction.hsmooth)

/-- The joint coefficient and the entry of the displayed expansion agree on
every level test, including those with arbitrary outside spherical factors. -/
theorem value (ho : HeckeOriginStatement.{v,w}) (he : ∀ f, (e f).val = f.val)
    (hinv : ∀ z ∈ canonicalSubgroup F X.G, X.D.θ z = z⁻¹) (hM : M.Realizes K S N d)
    {Q} (hQ : AtShell e N U t L Q) (f : X.Level V) (a : index N U t) :
    (levi C M r).joint (joint C N U) f (pair N U t a) = Q f a := by
  rw [hQ.value]
  exact ((ho C M r S N d hinv hM).2.1 V U f (e (includeLevel f)) (he _)).1
    (pair N U t a) |>.trans (hM.2 V U.contains _ _ _).2.symm

theorem at_radius (hf : FixedRadiusStatement.{0,0,0})
    (hb : Bounds (levi C M r) (joint C N U))
    {Q} (hQ : AtShell e N U t L Q)
    (hv : ∀ f a, (levi C M r).joint (joint C N U) f (pair N U t a) = Q f a) :
    (levi C M r).AtRadius (joint C N U) t L := by
  let H := levi C M r
  let J := joint C N U
  refine ⟨M.omega, hb.main, hb.proper, ?_, ?_, ?_⟩
  · intro f
    have bound := labelTraceBound_of_components J.labels X.U.K V H.B (H.terms V)
      (H.test (includeLevel f)) (hb.main f) (hb.proper f)
    have hs := ((hf J.twist.smooth X.U.K V J.K J.level J.pairs H.B (H.terms V)
      (H.test (includeLevel f))).2 bound J.norms.imaginarySize t).2
    have hsum : HasSum (fun a : index N U t => H.joint J f (pair N U t a))
        (L (includeLevel f)) := (hQ.total f).congr_fun fun a => hv f a
    exact hsum.unique hs
  · intro f g h hg a ha
    obtain ⟨g', hg', he⟩ := hQ.eigen f h
    have eq : g' = g := Subtype.ext (hg'.trans hg.symm)
    subst g'
    let b : index N U t := ⟨a.val, a.property, ha⟩
    exact (hv g b).trans ((he b).trans (congrArg (_ * ·) (hv f b).symm))
  · intro f
    apply Set.Finite.subset (((Q f).support.finite_toSet).image (family N U t))
    rintro _ ⟨a, ⟨ha, hn⟩, rfl⟩
    let b : index N U t := ⟨a.val, a.property, ha⟩
    exact ⟨b, Finsupp.mem_support_iff.mpr (fun h => hn ((hv f b).trans h)), rfl⟩

/-- Inputs to the displayed-pair expansion in addition to the summation laws. -/
structure Laws : Prop where
  displayed : HeckeDisplayedStatement.{v,w}
  bi : HeckeBiInvariantStatement.{v,w}
  shell : HeckeShellTypesStatement.{v,w}
  convolution : HeckeConvolutionStatement.{v,w}
  types : AdelicTestTypesStatement

end HeckeRealization

open HeckeRealization

/-- Realize the radius forms and their expansions simultaneously from a
discrete model, compatible displays and separate absolute trace bounds. -/
def HeckeRealizationStatement : Prop :=
  HeckeRealization.Laws.{v,w} → AdelicUnitSumStatement.{v,w} →
  AdelicLevelSumStatement.{v,w,0} → HeckeRegroupStatement.{v,w} →
  HeckeOriginStatement.{v,w} → FixedRadiusStatement.{0,0,0} →
  ∀ {F : Type} [Field F] [NumberField F]
    {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {T : AdelicTwist F X.G} {K : AdelicLevels F X.G}
    {ram : Finset (FinitePlace F)} {SpecIndex : Type w}
    (C : X.TestChart T K) (M : AdelicDiscreteModel T) (r : Label F X.G M.induction.hsmooth)
    (e : X.D.space → T.Test), (∀ f, (e f).val = f.val) →
    ∀ (S : AdelicSpectrum.{v,w} T K ram SpecIndex) (N : AdelicSpectralNorms T)
      (d : SpecIndex → ℂ),
    (∀ z ∈ canonicalSubgroup F X.G, X.D.θ z = z⁻¹) → M.Realizes K S N d →
    ∀ D : ∀ V, X.V ⊆ V → Display (X := X) S d V,
    (∀ V hV, Bounds (levi C M r) (joint C N (D V hV))) →
    ∃ (I : ℝ → X.D.space →ₗ[ℂ] ℂ) (R : ℝ → X.U.LevelParts X.D),
      (∀ t f, I t f = piece S N d t (e f)) ∧ (∀ t, ExpandsAt X.V (I t) (R t)) ∧
      AtLevels C M r N S d I ∧
      ∀ (V : Finset (FinitePlace F)) (hV : X.V ⊆ V) (t : ℝ),
        ∃ Q, AtShell e N (D V hV) t (I t) Q ∧
          (∀ f, R t V f = (Q f).mapDomain (family N (D V hV) t)) ∧
          (levi C M r).AtRadius (joint C N (D V hV)) t (I t)

end Langlands.Stabilization.Global
