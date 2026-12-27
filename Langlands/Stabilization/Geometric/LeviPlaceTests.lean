import Langlands.Stabilization.Geometric.LeviHeckeFactors
import Langlands.Stabilization.Geometric.LeviOrdinaryClasses
import Langlands.Stabilization.Geometric.LeviEpsilonFunctions

/-! # Local orbital test spaces in the epsilon products -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical CategoryTheory.MonObj Pointwise

universe u w r k l d t

namespace Langlands.Stabilization.Geometric

open GeometricTests
attribute [local instance] Component.pointTopology

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V}

private local instance (v : FinitePlace F) : ValuativeRel (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).valuativeRel
private local instance (v : FinitePlace F) : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).localField

/-- A local orbital family at the places of the product. The finite
argument sets retain their component labels. -/
structure LeviPlaceTests (ζ : W.Character) (K : ArchCompact W V) where
  unitary : ζ.IsUnitary
  frame : V → HaarFrame.{u}
  arch : ∀ a : InfinitePlace F, Sum.inl a ∈ V → Type w
  orbit : ∀ a ha, arch a ha → FactorOrbit ζ K ⟨.inl a, ha⟩
  indices : ∀ v : FinitePlace F, Sum.inr v ∈ V → (M.localGroup (.inr v)).Index → Type w
  chart : ∀ v hv j, OrbitalChart ((M.localGroup (.inr v)).component j).padicChart (indices v hv j)

namespace LeviPlaceTests

variable (D : LeviPlaceTests.{u,w} ζ K)

def tests : V → Tests.{u,w}
  | ⟨.inl a, ha⟩ => factorTests (D.frame ⟨.inl a, ha⟩) (D.orbit a ha)
  | ⟨.inr v, hv⟩ =>
    LocalLeviTests.tests v D.unitary (D.chart v hv) (D.frame ⟨.inr v, hv⟩)

def embed : ∀ i : V, (D.tests i).Test →ₗ[ℂ] ((M.localGroup i.val).toMultipleGroup.points → ℂ)
  | ⟨.inl a, ha⟩ => (localHecke ζ K ⟨.inl a, ha⟩).subtype
  | ⟨.inr v, hv⟩ =>
    LocalLeviTests.embed v D.unitary (D.chart v hv) (D.frame ⟨.inr v, hv⟩)

theorem faithful (i : V) : Function.Injective (D.embed i) := by
  rcases i with ⟨a | v, h⟩
  · exact (localHecke ζ K ⟨.inl a, h⟩).subtype_injective
  exact LocalLeviTests.embed_injective D.unitary v (D.chart v h) (D.frame ⟨.inr v, h⟩)

def ordinary : ∀ i : V, Submodule ℂ ((M.localGroup i.val).toMultipleGroup.points → ℂ)
  | ⟨.inl a, ha⟩ => localHecke ζ K ⟨.inl a, ha⟩
  | ⟨.inr v, hv⟩ =>
    LocalLeviTests.ordinary D.unitary v (D.chart v hv) (D.frame ⟨.inr v, hv⟩)

def Compact : ∀ i : V, (D.tests i).Q → Prop
  | ⟨.inl _, _⟩, _ => True
  | ⟨.inr v, hv⟩, x =>
    LocalLeviTests.FiniteHeights D.unitary v (D.chart v hv) (D.frame ⟨.inr v, hv⟩) x

theorem compact_iff (i : V) (x : (D.tests i).Q) :
    D.Compact i x ↔ ∃ f : (D.tests i).Test, D.embed i f ∈ D.ordinary i ∧
      (D.tests i).classOf f = x := by
  rcases i with ⟨a | v, h⟩
  · constructor
    · intro _
      obtain ⟨f, hf⟩ : ∃ f, (D.tests ⟨.inl a, h⟩).classOf f = x :=
        Submodule.mkQ_surjective _ x
      exact ⟨f, f.property, hf⟩
    · exact fun _ => trivial
  exact LocalLeviTests.finiteHeights_iff D.unitary v (D.chart v h) (D.frame ⟨.inr v, h⟩) x

variable (m : GlobalLeviEmbedding M G)

def Projected : ∀ i : V, (D.tests i).Q → Prop
  | ⟨.inl _, _⟩, _ => False
  | ⟨.inr v, hv⟩, x =>
    LocalLeviTests.Projected v D.unitary m (D.chart v hv) (D.frame ⟨.inr v, hv⟩) x

theorem projected_lift (i : V) (x : (D.tests i).Q) (hx : D.Projected m i x) :
    ∃ f : (D.tests i).Test, D.embed i f ∈ LocalLeviTests.specialAt D.unitary m i.val ∧
      (D.tests i).classOf f = x := by
  rcases i with ⟨a | v, h⟩
  · exact False.elim hx
  exact LocalLeviTests.representative D.unitary m v (D.chart v h) (D.frame ⟨.inr v, h⟩) x hx

variable (s : Finset V)

def special (v : s) := LocalLeviTests.specialAt D.unitary m v.val.val

theorem factors (hp : ∀ i, s ⊆ M.splittingCoordinates i (m.map i) V) :
    LeviFactors m ζ K s (fun v => D.special m s v ⊓ LinearMap.range (D.embed v))
      (fun i => D.ordinary i ⊓ LinearMap.range (D.embed i)) := by
  apply LocalLeviTests.factors D.unitary m hp (fun _ => inf_le_left)
  rintro i ⟨a | v, h⟩ f hf
  · exact localHecke_ordinary i hf.1
  exact LocalLeviTests.ordinaryFactor D.unitary v (D.chart v h)
    (D.frame ⟨.inr v, h⟩) K h i hf.1

abbrev functions := LeviEpsilon.functions D.tests D.embed s (D.special m s) D.ordinary

def regular := LeviEpsilon.regular D.tests D.embed D.faithful s (D.special m s) D.ordinary

theorem bounds (hp : ∀ i, s ⊆ M.splittingCoordinates i (m.map i) V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (c : m.Center Z W) (f : D.functions m s) :
    f.val ∈ almostCompact ζ K ∧
    f.val ∘ forgetHeight W V ∈ (hecke ζ V hV ((centralHeight W).2.2.2 V) K).space ∧
    ∀ (i : M.Index) (a : RealCharacterDual F (M.component i).G),
      ∃ C : Set (M.ComponentPoints V (M.indices V i)), IsCompact C ∧
        C ⊆ {x | (M.height V i x).toAdd = a} ∧
        tsupport (fun x => f.val ⟨M.indices V i, x⟩) ∩ {x | (M.height V i x).toAdd = a} ⊆
          (W.heightKernel i V : Set (M.ComponentPoints V (M.indices V i))) * C :=
  LeviEpsilon.bounds D.tests D.embed s (D.special m s) D.ordinary (D.factors m s hp) hV c f

variable {H : V → Type r} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {T : Type k} [AddCommGroup T] [Module ℂ T] {U : V → Type l} [∀ i, Nonempty (U i)]
  {p : MultilinearMap ℂ H T} (R : ProductEvaluation p U) (J : ∀ i, Submodule ℂ (H i))
  (b : ∀ i, H i →ₗ[ℂ] (D.tests i).Q)
  (hb : ∀ i x, D.Compact i (b i x))

include hb in
theorem epsilon (a : ∀ v : s, J v →ₗ[ℂ] (D.tests v).Q)
    (ha : ∀ (v : s) x, D.Projected m v (a v x)) :
    ∃ L : globalZero p Set.univ J →ₗ[ℂ] D.functions m s,
      (∀ x, D.regular m s (L x) =
        R.epsilon s J (fun v => (regularValues (D.tests v)).comp (a v))
          (fun i => (regularValues (D.tests i)).comp (b i)) x) ∧
      ∀ (Γ : V → Type t) (N : ∀ i, (D.tests i).Q →ₗ[ℂ] (Γ i → ℂ)) x,
        distributionProduct D.tests N (D.regular m s (L x)) =
          R.epsilon s J (fun v => (N v).comp (a v)) (fun i => (N i).comp (b i)) x :=
  LeviEpsilon.epsilon D.tests D.embed D.faithful s
    (D.special m s) D.ordinary R J a b (fun i x => (D.compact_iff i _).mp (hb i x))
    (fun v x => D.projected_lift m v _ (ha v x))

include hb in
theorem unstable {S : V → Type d} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    (σ : ∀ i, H i →ₗ[ℂ] S i) (q : T →ₗ[ℂ] PiTensorProduct ℂ S)
    (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))
    (a : ∀ v : s, (J v ⊓ LinearMap.ker (σ v) : Submodule ℂ (H v)) →ₗ[ℂ] (D.tests v).Q)
    (hk : ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (b i))
    (ha : ∀ (v : s) x, D.Projected m v (a v x)) :
    ∃ L : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T) →ₗ[ℂ] D.functions m s,
      (∀ x, D.regular m s (L x) =
        R.unstableEpsilon s J (fun i => (regularValues (D.tests i)).comp (b i)) σ q
          (fun v => (regularValues (D.tests v)).comp (a v)) x) ∧
      ∀ (Γ : V → Type t) (N : ∀ i, (D.tests i).Q →ₗ[ℂ] (Γ i → ℂ)) x,
        distributionProduct D.tests N (D.regular m s (L x)) =
          R.unstableEpsilon s J (fun i => (N i).comp (b i)) σ q
            (fun v => (N v).comp (a v)) x :=
  LeviEpsilon.unstable D.tests D.embed D.faithful s
    (D.special m s) D.ordinary R J b (fun i x => (D.compact_iff i _).mp (hb i x))
    σ q hq a hk (fun v x => D.projected_lift m v _ (ha v x))

end LeviPlaceTests
end Langlands.Stabilization.Geometric
