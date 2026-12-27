import Langlands.Stabilization.Geometric.LeviMeasuredPlaces

/-! # Orbital classes on the unrestricted product of the Levi groups -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula MeasureTheory
open Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u w

namespace Langlands.Stabilization.Geometric.LeviMeasuredPlaces

open GeometricTests OrbitalLift Ordinary.RationalTest
attribute [local instance] Component.pointTopology partTopology orbitMeasurableSpace
  component_group component_hausdorff component_locallyCompact place_secondCountable
  place_locallyCompact component_secondCountable

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V}
    (D : LeviMeasuredPlaces.{u,w} ζ K) (q : ∀ i, (D.places.tests i).Index)

/-- Product measure on the centralizer quotient in the unrestricted group. -/
def fullMeasure : QuotientMeasure (D.tuple q) :=
  quotientProduct (piCentralizerQuotientHomeomorph (D.tuple q)) id
    (fun i => (D.argument i (q i)).m) (fun _ => rfl) (fun _ _ _ => rfl)

def fullPull : (M.Points V → ℂ) →ₗ[ℂ] (OrbitSpace (D.tuple q) → ℂ) where
  toFun f := twistedOrbitFunction (MonoidHom.id _) (D.tuple q)
    (fun y => f ⟨D.components q, y⟩)
  map_add' _ _ := by funext z; exact Quotient.inductionOn z fun _ => rfl
  map_smul' _ _ := by funext z; exact Quotient.inductionOn z fun _ => rfl

/-- Almost compact tests for which all the indicated integrals converge. -/
def fullSpace : Submodule ℂ (M.Points V → ℂ) where
  carrier := {f | f ∈ almostCompact ζ K ∧
    ∀ q, Integrable (D.fullPull q f) (D.fullMeasure q).ν}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ => by simp⟩
  add_mem' {f g} hf hg := by
    refine ⟨Submodule.add_mem _ hf.1 hg.1, fun q => ?_⟩
    rw [map_add]
    exact (hf.2 q).add (hg.2 q)
  smul_mem' c f hf := by
    refine ⟨Submodule.smul_mem _ c hf.1, fun q => ?_⟩
    rw [map_smul]
    exact (hf.2 q).smul c

def fullIntegral : D.fullSpace →ₗ[ℂ] ℂ where
  toFun f := ∫ z, D.fullPull q f.val z ∂(D.fullMeasure q).ν
  map_add' f g := by
    rw [Submodule.coe_add, map_add]
    exact integral_add (f.property.2 q) (g.property.2 q)
  map_smul' c f := by
    rw [Submodule.coe_smul_of_tower, map_smul]
    exact integral_smul c (D.fullPull q f.val)

def fullTests (frame : HaarFrame.{u}) : Tests.{u,max u w} where
  Test := D.fullSpace
  haar := frame
  Index := ∀ i, (D.places.tests i).Index
  orbital := D.fullIntegral

theorem full_product (f : M.Points V → ℂ) (g : ∀ i, (D.places.tests i).Test)
    (hf : ∀ x : M.Points V, f x = ∏ i, D.places.embed i (g i) ⟨x.1 i, x.2 i⟩) :
    Integrable (D.fullPull q f) (D.fullMeasure q).ν ∧
    (∫ z, D.fullPull q f z ∂(D.fullMeasure q).ν) =
      ∏ i, (D.places.tests i).orbital (q i) (g i) := by
  let d := fun (i : V) (y : ((M.localGroup i.val).component (D.components q i)).points) =>
    D.places.embed i (g i) ⟨D.components q i, y⟩
  let Φ := fun (i : V) => twistedOrbitFunction (MonoidHom.id _) (D.tuple q i) (d i)
  have he : D.fullPull q f = fun z =>
      ∏ i, Φ i (piCentralizerQuotientHomeomorph (D.tuple q) z i) := by
    funext z
    refine Quotient.inductionOn z fun a => ?_
    exact hf ⟨D.components q, a⁻¹ * D.tuple q * a⟩
  rw [he]
  let e := piCentralizerQuotientHomeomorph (D.tuple q)
  let m := fun i => (D.argument i (q i)).m
  refine ⟨integrable_quotientProduct e id m (fun _ => rfl) (fun _ _ _ => rfl)
    Φ (fun i => (D.local_value i (q i) (g i)).1), ?_⟩
  exact (integral_quotientProduct e id m (fun _ => rfl) (fun _ _ _ => rfl) Φ).trans
    (Finset.prod_congr rfl fun i _ => (D.local_value i (q i) (g i)).2)

variable (l : GlobalLeviEmbedding M G) (s : Finset V)

theorem full_value (f : D.places.functions l s) :
    Integrable (D.fullPull q f.val) (D.fullMeasure q).ν ∧
      (∫ z, D.fullPull q f.val z ∂(D.fullMeasure q).ν) = D.places.regular l s f q := by
  induction f using LeviEpsilon.functions_induction D.places.tests D.places.embed s
      (D.places.special l s) D.places.ordinary with
  | prod f v g _ _ hf =>
    unfold LeviPlaceTests.regular
    rw [LeviEpsilon.regular_product _ _ _ _ _ _ f g hf]
    exact D.full_product q f.val g hf
  | zero => simp
  | add f g hf hg =>
    rw [Submodule.coe_add, map_add, map_add, Pi.add_apply, ← hf.2, ← hg.2]
    exact ⟨hf.1.add hg.1, integral_add hf.1 hg.1⟩
  | smul c f hf =>
    rw [Submodule.coe_smul_of_tower, map_smul, map_smul, Pi.smul_apply, ← hf.2]
    exact ⟨hf.1.smul c, integral_smul c _⟩

variable (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (c : l.Center Z W)
    (frame : HaarFrame.{u})

/-- The support and regularity estimates and convergence together put
the entire representative space in the domain of the orbital quotient. -/
def fullTest (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (c : l.Center Z W) :
    D.places.functions l s →ₗ[ℂ] D.fullSpace :=
  (D.places.functions l s).subtype.codRestrict _ fun f =>
    ⟨(D.places.bounds l s hp hV c f).1, fun p => (D.full_value p l s f).1⟩

/-- Pass to the full orbital class before imposing the central height condition. -/
def fullClass (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (c : l.Center Z W) (frame : HaarFrame.{u}) :
    D.places.functions l s →ₗ[ℂ] (D.fullTests frame).Q :=
  (D.fullTests frame).classOf.comp (D.fullTest l s hp hV c)

theorem fullClass_values (f : D.places.functions l s) :
    regularValues (D.fullTests frame) (D.fullClass l s hp hV c frame f) =
      D.places.regular l s f := by
  funext p
  exact (D.full_value p l s f).2

theorem fullClass_eq_iff (f g : D.places.functions l s) :
    D.fullClass l s hp hV c frame f = D.fullClass l s hp hV c frame g ↔
      D.places.regular l s f = D.places.regular l s g := by
  rw [← D.fullClass_values l s hp hV c frame f, ← D.fullClass_values l s hp hV c frame g]
  exact (regularValues_injective _).eq_iff.symm

theorem fullClass_restrict (hq : D.tuple q ∈ W.domain V (D.components q))
    (f : D.places.functions l s) :
    (D.fullTests frame).eval q (D.fullClass l s hp hV c frame f) =
      orbitalIntegral (D.lift q hq) (productMeasure hV _ (D.measures q hq)).ν
        (fun y => f.val ⟨D.components q, y.val⟩) :=
  (congrFun (D.fullClass_values l s hp hV c frame f) q).trans (D.integral q hq l s hV f).2.symm

end Langlands.Stabilization.Geometric.LeviMeasuredPlaces
