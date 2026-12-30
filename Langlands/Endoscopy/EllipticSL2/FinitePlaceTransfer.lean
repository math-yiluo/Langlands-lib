import Langlands.Endoscopy.EllipticSL2.PadicSimultaneous
import Langlands.Endoscopy.EllipticSL2.CayleyCoordinates
import Langlands.Global.CompletionPadic

/-! # Elliptic transfer at finite places in norm-one coordinates -/

noncomputable section
open scoped MatrixGroups Topology
open Filter MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2.FiniteSheets
set_option autoImplicit false

section Local

variable {p : ℕ} [Fact p.Prime]

private local instance (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField
attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact torus_t2 sl2_locallyCompact

private local instance (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

variable (F : PadicField.{0} p) (d : F.Carrier)

abbrev Source := SchwartzBruhat (SL(2, F.Carrier))
abbrev Target := SchwartzBruhat (Torus d)

private local instance : MeasurableSpace (SL(2, F.Carrier)) := borel _
private local instance : BorelSpace (SL(2, F.Carrier)) := ⟨rfl⟩
private local instance : MeasurableSpace (Torus d) := borel _
private local instance : BorelSpace (Torus d) := ⟨rfl⟩

/-- Independent choices of additive character, scale and Haar measures at one place. -/
structure Normalization where
  ψ : NontrivialAdditiveCharacter F
  t : F.Carrierˣ
  dg : Measure (SL(2, F.Carrier))
  dt : Measure (Torus d)
  haarGroup : dg.IsHaarMeasure
  haarTorus : dt.IsHaarMeasure

def Normalization.ofCharacter [Fact (¬ IsSquare d)] (ψ : NontrivialAdditiveCharacter F)
    (t : F.Carrierˣ) : Normalization F d where
  ψ := ψ
  t := t
  dg := Measure.haar
  dt := Measure.haar
  haarGroup := inferInstance
  haarTorus := inferInstance

variable {F d} [Fact (¬ IsSquare d)]

/-- Projection of a torus test onto the inversion-invariant functions. -/
def evenPart (g : Target F d) : Target F d :=
  ⟨fun z => (g z + g z⁻¹) / 2,
    g.locallyConstant.comp₂ (g.locallyConstant.comp_continuous continuous_inv)
      (fun x y => (x + y) / 2), HasCompactSupport.of_compactSpace _⟩

theorem evenPart_inv (g : Target F d) (z : Torus d) : evenPart g z⁻¹ = evenPart g z := by
  change (g z⁻¹ + g (z⁻¹)⁻¹) / 2 = (g z + g z⁻¹) / 2
  rw [inv_inv, add_comm]

namespace Normalization
variable (N : Normalization F d)

def transfer : Source F →ₗ[ℂ] Target F d := by
  letI := N.haarGroup
  exact padicTransfer d N.ψ N.dg N.dt N.t

theorem transfer_inv (f : Source F) (z : Torus d) :
    N.transfer f z⁻¹ = N.transfer f z := by
  let _ := N.haarGroup
  exact padicTransfer_inv N.ψ N.dg N.dt N.t f z

theorem exists_orbits :
    ∃ u : F.Carrierˣ, u ∉ normSubgroup d ∧ ∃ m : RegularMeasures d u,
      (∀ z hz, CompatibleOrbits N.dg N.dt (m z hz)) ∧
      ∀ (f : Source F) (g : Target F d),
        Transfers f (residueNormalizedAbsoluteValue F.Carrier) (padicLambda d N.ψ) N.t m g ↔
          g = N.transfer f := by
  let _ := N.haarGroup
  let _ := N.haarTorus
  exact exists_padicTransfer N.ψ N.dg N.dt N.t

theorem exists_evenSource (f₀ : Source F) :
    ∃ s : Target F d → Source F, ∀ g,
      SameEllipticIntegrals N.dg (s g) f₀ ∧ N.transfer (s g) = evenPart g := by
  let _ := N.haarGroup
  let _ := N.haarTorus
  have h (g : Target F d) : ∃ f : Source F,
      SameEllipticIntegrals N.dg f f₀ ∧ N.transfer f = evenPart g := by
    have hd : Pairwise (fun _ _ : Unit => ¬ IsSquare (d * d)) :=
      fun i j h => (h (Subsingleton.elim i j)).elim
    obtain ⟨f,_,hf,he⟩ := padicTransfer_prescribe N.dg (fun _ : Unit => d)
      (fun _ => N.dt) (fun _ => N.ψ) (fun _ => N.t) hd f₀ (fun _ => evenPart g)
      (fun _ => evenPart_inv g)
    exact ⟨f,hf,(he ()).symm⟩
  exact Classical.axiomOfChoice h

end Normalization

theorem coords_embedding (F : PadicField.{0} p) (d : F.Carrier) [Fact (¬ IsSquare d)] :
    Topology.IsEmbedding (Cayley.coords (d := d)) := by
  refine (Continuous.isClosedEmbedding ?_ (Cayley.coords_injective d)).isEmbedding
  refine Continuous.prodMk ?_ (torus_im_continuous d)
  change Continuous (fun z : Torus d => (embed d z).val 0 0)
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.comp
    (embed_isEmbedding d).continuous).matrix_elem 0 0

theorem tendsto_eval {X : Type*} {l : Filter X} {y : X → Torus d} {w : Torus d}
    (g : Target F d) (hy : Tendsto (Cayley.coords ∘ y) l (𝓝 (Cayley.coords w))) :
    Tendsto (fun x => g (y x)) l (𝓝 (g w)) :=
  (g.continuous.tendsto w).comp ((coords_embedding F d).tendsto_nhds_iff.mpr hy)

end Local

open Langlands.Global Langlands.Global.CompletionPadic

variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (d : K)

abbrev radicand := algebraMap K (FiniteCompletion K v) d

theorem tendsto_eval_atPlace [Fact (¬ IsSquare (radicand v d))]
    {X : Type*} {l : Filter X} {y : X → Torus (radicand v d)} {w : Torus (radicand v d)}
    (g : Target (padicField v) (radicand v d))
    (hy : Tendsto (Cayley.coords ∘ y) l (𝓝 (Cayley.coords w))) :
    Tendsto (fun x => g (y x)) l (𝓝 (g w)) := by
  apply tendsto_eval (F := padicField v) g
  let P (t : TopologicalSpace (FiniteCompletion K v)) : Prop :=
    letI := t
    Tendsto (Cayley.coords ∘ y) l (𝓝 (Cayley.coords w))
  exact (congrArg P (completion_topology_eq v)).mp hy

end Langlands.Endoscopy.EllipticSL2.FiniteSheets
