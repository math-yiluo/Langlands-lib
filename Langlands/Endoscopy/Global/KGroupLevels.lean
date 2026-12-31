import Langlands.Endoscopy.Global.EllipticData
import Langlands.Stabilization.Geometric.ComponentLevels
import Langlands.Stabilization.Geometric.KGroupAssembly
import Langlands.BruhatTits.Unipotent.RationalPointCompactOpen
import Langlands.Endoscopy.Global.AuxiliaryFamily

/-! # Compact open levels in the local product of a global K-family -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Endoscopy.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.KGroupAssembly

variable {F : Type} [Field F] [NumberField F]

section Local

variable {v : FinitePlace F} (D : Component (AtPlace F (.inr v)))

local instance valuation (v : FinitePlace F) : ValuativeRel (FiniteCompletion F v) :=
  FiniteCompletion.valuativeRel v

local instance localField (v : FinitePlace F) : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
  FiniteCompletion.isNonarchimedeanLocalField v

/-- A level realized by a reductive integral model on the specified local component. -/
def ModelLevel (K : Subgroup D.points) : Prop :=
  ∃ M : IntegralModel ↥𝒪[FiniteCompletion F v] (FiniteCompletion F v) D.G,
    IsReductive M.group ∧ M.integralPoints = K

private theorem modelLevel_compactOpen (K : Subgroup D.points) (h : ModelLevel D K) :
    letI := D.pointTopology
    IsCompact (K : Set D.points) ∧ IsOpen (K : Set D.points) := by
  obtain ⟨M, _, rfl⟩ := h
  let := D.reductive.isAffineHom
  let := isAffine_of_isAffineHom D.G.X.hom
  exact ⟨M.isCompact_integralPoints_localField, M.isOpen_integralPoints_localField⟩

/-- Keep an existing reductive level, choose one if available, and otherwise
use a compact open subgroup from local profiniteness. -/
private theorem exists_level (U : Subgroup D.points) :
    ∃ K : Subgroup D.points,
      (letI := D.pointTopology
       IsCompact (K : Set D.points) ∧ IsOpen (K : Set D.points)) ∧
      (ModelLevel D U → K = U) ∧ ((∃ V, ModelLevel D V) → ModelLevel D K) := by
  by_cases h : ModelLevel D U
  · exact ⟨U, modelLevel_compactOpen D U h, fun _ => rfl, fun _ => h⟩
  by_cases h' : ∃ V, ModelLevel D V
  · obtain ⟨V, hV⟩ := h'
    exact ⟨V, modelLevel_compactOpen D V hV, fun hu => (h hu).elim, fun _ => hV⟩
  let := D.reductive.isAffineHom
  let := D.reductive.smooth
  let := isAffine_of_isAffineHom D.G.X.hom
  let := Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology (FiniteCompletion F v) D.G.X
  obtain ⟨K, hK⟩ := BruhatTits.rationalPoint_exists_compactOpenSubgroup (FiniteCompletion F v) D.G
  exact ⟨K.toSubgroup, ⟨hK, K.isOpen⟩, fun hu => (h hu).elim, fun hV => (h' hV).elim⟩

end Local

section Global

variable (A : KFamily F) (L : ∀ v : Place F, LocalKGroup (AtPlace F v))
    (l : ∀ v, Localization A.toMultipleGroup (L v).toMultipleGroup)
    (h : Function.Bijective (fun i v => (l v).index i))
    (hf : ∀ v : FinitePlace F, Subsingleton (L (.inr v)).Index) (i₀ : A.Index)

/-- The designated localization at a finite place, viewed with an arbitrary
index of that local family using uniqueness of its index. -/
def atIndex (v : FinitePlace F) (j : (L (.inr v)).Index) :
    ComponentLocalization (A.component i₀) ((L (.inr v)).component j) :=
  (hf v).elim ((l (.inr v)).index i₀) j ▸ (l (.inr v)).component i₀

/-- Choose the level from the designated component, preserving every level
already realized by a reductive model. -/
def integral (v : FinitePlace F) (j : (L (.inr v)).Index) :
    Subgroup ((L (.inr v)).component j).points :=
  (exists_level ((L (.inr v)).component j) (atIndex A L l hf i₀ v j).level).choose

theorem compactOpen (v : FinitePlace F) (j : (L (.inr v)).Index) :
    letI := ((L (.inr v)).component j).pointTopology
    IsCompact (integral A L l hf i₀ v j : Set ((L (.inr v)).component j).points) ∧
      IsOpen (integral A L l hf i₀ v j : Set ((L (.inr v)).component j).points) :=
  (exists_level _ (atIndex A L l hf i₀ v j).level).choose_spec.1

private theorem atIndex_heq (v : FinitePlace F) (j : (L (.inr v)).Index) :
    HEq (atIndex A L l hf i₀ v j).level ((l (.inr v)).component i₀).level := by
  cases (hf v).elim ((l (.inr v)).index i₀) j
  rfl

theorem eventually_integral_heq :
    ∀ᶠ v : FinitePlace F in cofinite, ∀ j : (L (.inr v)).Index,
      HEq (integral A L l hf i₀ v j) ((l (.inr v)).component i₀).level := by
  filter_upwards [ComponentLocalization.eventually_reductive_level (A.component i₀)]
    with v hv j
  let b := atIndex A L l hf i₀ v j
  have he : integral A L l hf i₀ v j = b.level :=
    (exists_level _ b.level).choose_spec.2.1 (hv b)
  rw [he]
  exact atIndex_heq A L l hf i₀ v j

variable (hc : ∀ i : A.Index, ∀ᶠ v : FinitePlace F in cofinite,
    HEq ((l (.inr v)).component i).level ((l (.inr v)).component i₀).level)

include hc in
theorem restricted (i : A.Index) (x : ∀ v, ((L v).component ((l v).index i)).points) :
    (∃ y : AdelicGroupPoints F (A.component i).G, ∀ v, ((l v).component i).atPlace y = x v) ↔
      ∀ᶠ v : FinitePlace F in cofinite, x (.inr v) ∈ integral A L l hf i₀ v ((l (.inr v)).index i) := by
  refine (ComponentLocalization.restricted_level (fun v => (l v).component i) x).trans ?_
  have he : ∀ᶠ v : FinitePlace F in cofinite,
      ((l (.inr v)).component i).level = integral A L l hf i₀ v ((l (.inr v)).index i) := by
    filter_upwards [hc i, eventually_integral_heq A L l hf i₀] with v hi h₀
    exact eq_of_heq (hi.trans (h₀ _).symm)
  constructor
  · intro hx
    filter_upwards [he, hx] with v hv hmem
    rwa [← hv]
  · intro hx
    filter_upwards [he, hx] with v hv hmem
    rwa [hv]

/-- Equip the given family with the local product and levels chosen through `i₀`.
Comparison of the finite-place subgroups is required only almost everywhere. -/
def withLevels : GlobalKGroup F :=
  assemble A L l h hf (integral A L l hf i₀) (compactOpen A L l hf i₀)
    (restricted A L l hf i₀ hc)

/-- For each finite component admitting a reductive model the chosen subgroup
is realized by some such model, even at the exceptions to the spreading. -/
theorem integral_model (v : FinitePlace F) (j : (L (.inr v)).Index)
    (hm : ∃ V, ModelLevel ((L (.inr v)).component j) V) :
    ModelLevel ((L (.inr v)).component j) (integral A L l hf i₀ v j) :=
  (exists_level _ (atIndex A L l hf i₀ v j).level).choose_spec.2.2 hm

include h hf hc in
/-- The existence conclusion from a localizable K-family and the local theorem
on reductive integral models of unramified groups. -/
theorem exists_of_localizations
    (models : ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K] (G : GroupScheme (Spec (CommRingCat.of K))),
        Conventions.groupUnramified G → ∃ M : IntegralModel ↥𝒪[K] K G, IsReductive M.group)
    (U : GroupScheme (Spec (CommRingCat.of F))) (hU : (A.component i₀).G = U)
    (hπ : ∀ i, IsIso (A.component i).π)
    (c : ∀ v : Place F, ClosureMap F (AtPlace F v)) (hb : ∀ v, (l v).closure = c v) :
    ∃ (H : GlobalKGroup F) (i : H.Index),
      (H.component i).G = U ∧ (∀ j, IsIso (H.component j).π) ∧
      (∀ v, (H.localization v).closure = c v) ∧
      ∀ v : FinitePlace F,
        IsUnramifiedGroup v ((GroupScheme.baseChange (algebraBaseMap F (AtPlace F (.inr v)))).obj U) →
        let j := (H.localization (.inr v)).index i
        let G := ((H.localGroup (.inr v)).component j).G
        IsUnramifiedGroup v G ∧
          (letI := FiniteCompletion.valuativeRel v
           ∃ M : IntegralModel ↥𝒪[FiniteCompletion F v] (FiniteCompletion F v) G,
             IsReductive M.group ∧ M.integralPoints = H.integral v j) := by
  refine ⟨withLevels A L l h hf i₀ hc, i₀, hU, hπ, hb, ?_⟩
  intro v hv
  rw [← hU] at hv
  let j := (l (.inr v)).index i₀
  let D := (L (.inr v)).component j
  have hd : IsUnramifiedGroup v D.G := hv.of_iso ((l (.inr v)).component i₀).iso.symm
  refine ⟨hd, integral_model A L l hf i₀ v j ?_⟩
  let := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
    FiniteCompletion.isNonarchimedeanLocalField v
  obtain ⟨M, hM⟩ := models (FiniteCompletion F v) D.G hd
  exact ⟨M.integralPoints, M, hM, rfl⟩

end Global

end Langlands.Stabilization.Geometric.KGroupAssembly
