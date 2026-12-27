import Langlands.Stabilization.Geometric.LeviFullOrbit

/-! Restriction of measured orbital classes to the central height domain. -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula MeasureTheory
open Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u w

namespace Langlands.Stabilization.Geometric.LeviMeasuredPlaces

open GeometricTests OrbitalLift Ordinary.RationalTest
attribute [local instance] Component.pointTopology partTopology orbitMeasurableSpace
  orbitBorelSpace orbitSnd component_group component_hausdorff component_locallyCompact
  place_secondCountable place_locallyCompact component_secondCountable

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character} {K : ArchCompact W V}
    (D : LeviMeasuredPlaces.{u,w} ζ K) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)

abbrev HeightIndex := {q : ∀ i, (D.places.tests i).Index // D.tuple q ∈ W.domain V (D.components q)}

variable (a : D.HeightIndex)

private theorem map_trans_symm {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [BorelSpace A] [BorelSpace B] [BorelSpace C]
    (e : A ≃ₜ B) (f : B ≃ₜ C) (m : Measure C) :
    (m.map (e.trans f).symm).map e.toMeasurableEquiv = m.map f.symm := by
  rw [Measure.map_map e.toMeasurableEquiv.measurable (e.trans f).symm.measurable]
  exact congrArg (fun g : C → B => m.map g) (funext fun z => e.apply_symm_apply (f.symm z))

/-- The inclusion of the height domain induces an equivalence on orbital parameters. -/
def inclusion (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (a : D.HeightIndex) :
    OrbitSpace (D.lift a.val a.property) ≃ₜ OrbitSpace (D.tuple a.val) :=
  centralQuotient _ (closed_domain W V (D.components a.val))
    (W.heightCorrection hV _) (D.lift a.val a.property)

theorem map_heightMeasure :
    (productMeasure hV (D.lift a.val a.property) (D.measures a.val a.property)).ν.map
      (D.inclusion hV a).toMeasurableEquiv = (D.fullMeasure a.val).ν := by
  exact map_trans_symm (D.inclusion hV a) (piCentralizerQuotientHomeomorph (D.tuple a.val))
    (Measure.pi fun i => (D.argument i (a.val i)).m.ν)

def restrictHeight : D.fullSpace →ₗ[ℂ] (W.Domain V → ℂ) :=
  LinearMap.pi fun x => (LinearMap.proj (forgetHeight W V x)).comp D.fullSpace.subtype

def heightPull : (W.Domain V → ℂ) →ₗ[ℂ] (OrbitSpace (D.lift a.val a.property) → ℂ) where
  toFun g := twistedOrbitFunction (MonoidHom.id _) (D.lift a.val a.property)
    (fun y => g ⟨D.components a.val, y⟩)
  map_add' _ _ := by funext z; exact Quotient.inductionOn z fun _ => rfl
  map_smul' _ _ := by funext z; exact Quotient.inductionOn z fun _ => rfl

theorem pull_restrict (f : D.fullSpace) :
    D.heightPull a (D.restrictHeight f) = D.fullPull a.val f.val ∘
      (D.inclusion hV a).toMeasurableEquiv := by
  funext z
  exact Quotient.inductionOn z fun _ => rfl

theorem height_integrable (g : LinearMap.range D.restrictHeight) :
    Integrable (D.heightPull a g.val)
      (productMeasure hV (D.lift a.val a.property) (D.measures a.val a.property)).ν := by
  obtain ⟨f, hf⟩ := g.property
  rw [← hf, D.pull_restrict hV, ← integrable_map_equiv, D.map_heightMeasure]
  exact f.property.2 a.val

private def integratePull {A B : Type*} [AddCommGroup A] [Module ℂ A] [MeasurableSpace B]
    (m : Measure B) (r : A →ₗ[ℂ] (B → ℂ)) (h : ∀ f, Integrable (r f) m) : A →ₗ[ℂ] ℂ where
  toFun f := ∫ z, r f z ∂m
  map_add' f g := by rw [map_add]; exact integral_add (h f) (h g)
  map_smul' c f := by rw [map_smul]; exact integral_smul c (r f)

/-- Actual orbital integration on the image of restriction. -/
def heightIntegral (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (a : D.HeightIndex) :
    LinearMap.range D.restrictHeight →ₗ[ℂ] ℂ :=
  integratePull (productMeasure hV (D.lift a.val a.property) (D.measures a.val a.property)).ν
    ((D.heightPull a).comp (LinearMap.range D.restrictHeight).subtype) (D.height_integrable hV a)

theorem heightIntegral_restrict (f : D.fullSpace) :
    D.heightIntegral hV a (D.restrictHeight.rangeRestrict f) = D.fullIntegral a.val f := by
  change (∫ z, D.heightPull a (D.restrictHeight f) z ∂(productMeasure hV
    (D.lift a.val a.property) (D.measures a.val a.property)).ν) = _
  rw [D.pull_restrict hV]
  exact (integral_map_equiv (D.inclusion hV a).toMeasurableEquiv
    (D.fullPull a.val f.val)).symm.trans (by rw [D.map_heightMeasure]; rfl)

variable (frame : HaarFrame.{u})

def heightTests (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (frame : HaarFrame.{u}) :
    Tests.{u,max u w} where
  Test := LinearMap.range D.restrictHeight
  Index := D.HeightIndex
  haar := frame
  orbital := D.heightIntegral hV

def restrictClasses : (D.fullTests frame).Q →ₗ[ℂ] (D.heightTests hV frame).Q :=
  (D.fullTests frame).kernel.liftQ
    ((D.heightTests hV frame).classOf.comp D.restrictHeight.rangeRestrict) (by
      intro f hf
      change (show (D.heightTests hV frame).Test from D.restrictHeight.rangeRestrict f) ∈
        LinearMap.ker (D.heightTests hV frame).classOf
      rw [Tests.ker_classOf]
      apply (Submodule.mem_iInf _).mpr
      intro a
      exact (D.heightIntegral_restrict hV a f).trans ((Submodule.mem_iInf _).mp hf a.val))

theorem restrictClasses_surjective : Function.Surjective (D.restrictClasses hV frame) := by
  intro x
  obtain ⟨f, rfl⟩ := (D.heightTests hV frame).kernel.mkQ_surjective x
  obtain ⟨g,hg⟩ := f.property
  have he : D.restrictHeight.rangeRestrict g = f := Subtype.ext hg
  exact ⟨(D.fullTests frame).classOf g, congrArg (D.heightTests hV frame).classOf he⟩

theorem restrictClasses_eval (x : (D.fullTests frame).Q) :
    (D.heightTests hV frame).eval a (D.restrictClasses hV frame x) =
      (D.fullTests frame).eval a.val x := by
  obtain ⟨f,rfl⟩ := (D.fullTests frame).kernel.mkQ_surjective x
  exact D.heightIntegral_restrict hV a f

end Langlands.Stabilization.Geometric.LeviMeasuredPlaces
