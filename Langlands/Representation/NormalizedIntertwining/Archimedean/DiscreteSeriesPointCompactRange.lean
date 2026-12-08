import Langlands.Representation.Archimedean.SmoothKFiniteAdmissibility
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCompactExtension
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCompactLevi
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCompactLift

/-!
# Lifting induced functions through a compact Levi coefficient map

If the compact slices of an induced function lie pointwise in the range of
a compact Levi intertwiner, they have a preimage that is itself the restriction
of a normalized induced function.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}

/-- Compact restriction as a map to covariant functions valued in the
product of the block `K`-finite coefficient spaces. -/
def compactRestrictionToCoindV (π : Blocks F B) (s : Fin B.length → ℂ) :
    inducedKFinite π s →ₗ[ℂ] (compactLeviProductRep π).coindV (compactLeviInclusion B) :=
  (LinearMap.pi fun k : unitaryCompact F N =>
    ((sliceLinear s k.val).comp (inducedKFinite π s).subtype).codRestrict _
      (fun f => slice_mem_kFiniteLeviProduct f k)).codRestrict _ fun f => by
    intro q k
    apply Subtype.ext
    funext m
    change slice B s f.val (B.leviEmbedding F q.val * k.val) m =
      slice B s f.val k.val (m * q.val)
    simp only [slice, map_mul, inducingCharacter_mul, inducingCharacter_eq_one s q.property,
      mul_one, mul_assoc]

private abbrev compactRestrictionAction (π : Blocks F B) (s : Fin B.length → ℂ) :
    Representation ℂ (unitaryCompact F N) (inducedKFinite π s) :=
  (inducedRep π s).comp (unitaryCompactMatrix F N)

private theorem compactRestriction_action (s : Fin B.length → ℂ)
    (k : unitaryCompact F N) (f : inducedKFinite π s) :
    compactRestrictionToCoindV π s (compactRestrictionAction π s k f) =
      (compactLeviProductRep π).coind (compactLeviInclusion B) k
        (compactRestrictionToCoindV π s f) := by
  apply Subtype.ext
  funext a
  apply Subtype.ext
  change slice B s
    (Whittaker.rightTranslation ℂ (GeneralLinear N F)
      (Unitary.toUnits (unitaryCompactMatrix F N k)) f.val) a.val =
    slice B s f.val (a.val * k.val)
  rw [toUnits_unitaryCompactMatrix, slice_mul_right]

private theorem compactRestriction_finite (s : Fin B.length → ℂ) (f : inducedKFinite π s) :
    FiniteDimensional ℂ (FiniteVectors.orbitSpan
      ((compactLeviProductRep π).coind (compactLeviInclusion B)) (compactRestrictionToCoindV π s f)) := by
  have : FiniteDimensional ℂ (FiniteVectors.orbitSpan (inducedRep π s) f) :=
    kFiniteRep_isFiniteVector (inducedSpace π s)
      (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k) f
  have : FiniteDimensional ℂ (FiniteVectors.orbitSpan (compactRestrictionAction π s) f) := by
    apply Submodule.finiteDimensional_of_le (S₂ := FiniteVectors.orbitSpan (inducedRep π s) f)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact FiniteVectors.action_mem_orbitSpan _ (unitaryCompactMatrix F N k) f
  let C := (compactLeviProductRep π).coindV (compactLeviInclusion B)
  let T : Submodule ℂ C := FiniteVectors.orbitSpan
    ((compactLeviProductRep π).coind (compactLeviInclusion B)) (compactRestrictionToCoindV π s f)
  let W : Submodule ℂ C :=
    (FiniteVectors.orbitSpan (compactRestrictionAction π s) f).map (compactRestrictionToCoindV π s)
  have : Module.Finite ℂ W := Module.Finite.map
    (FiniteVectors.orbitSpan (compactRestrictionAction π s) f) (compactRestrictionToCoindV π s)
  have hle : T ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨compactRestrictionAction π s k f, FiniteVectors.action_mem_orbitSpan _ k f,
      compactRestriction_action s k f⟩
  let : AddCommGroup C := C.addCommGroup
  let : AddCommGroup W := W.addCommGroup
  have : IsNoetherian ℂ W := isNoetherian_of_isNoetherianRing_of_finite ℂ W
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

set_option maxHeartbeats 2000000 in
private theorem continuous_on_compactRestriction_orbit (s : Fin B.length → ℂ)
    (f : inducedKFinite π s)
    (A : (compactLeviProductRep π).coindV (compactLeviInclusion B) →ₗ[ℂ] ℂ) :
    Continuous fun k : unitaryCompact F N =>
      A ((compactLeviProductRep π).coind (compactLeviInclusion B) k
        (compactRestrictionToCoindV π s f)) := by
  have hc := kFiniteRep_continuous (inducedSpace π s) (fun _ hg => hg.1)
    (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k) f
    (A.comp (compactRestrictionToCoindV π s))
  refine (hc.comp (continuous_unitaryCompactMatrix F N)).congr fun k => ?_
  exact congrArg A (compactRestriction_action s k f)

private theorem compactLift_with_continuity
    {H K U V : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [Group K] [TopologicalSpace K] [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (ι : H →* K) {κ : Representation ℂ H U} {κ' : Representation ℂ H V}
    (q : κ.IntertwiningMap κ')
    (hfin : ∀ x : U, FiniteDimensional ℂ (FiniteVectors.orbitSpan κ x))
    (hweak : ∀ (ℓ : U →ₗ[ℂ] ℂ) (x : U), Continuous fun h => ℓ (κ h x))
    (v : κ'.coindV ι) (hv : FiniteDimensional ℂ (FiniteVectors.orbitSpan (κ'.coind ι) v))
    (hpoint : ∀ k, v.val k ∈ LinearMap.range q.toLinearMap)
    (hcont : ∀ A : κ'.coindV ι →ₗ[ℂ] ℂ, Continuous fun k => A (κ'.coind ι k v)) :
    ∃ u : κ.coindV ι, Representation.coindMap ι q u = v ∧
      FiniteDimensional ℂ (FiniteVectors.orbitSpan (κ.coind ι) u) ∧
        ∀ ℓ : U →ₗ[ℂ] ℂ, Continuous fun k => ℓ (u.val k) := by
  obtain ⟨u, hq, hu, L, hL⟩ := compactFiniteCoinductionLift ι q hfin hweak v hv hpoint
  refine ⟨u, hq, hu, fun ℓ => ?_⟩
  obtain ⟨A, hA⟩ := LinearMap.exists_extend (ℓ.comp L)
  refine (hcont A).congr fun k => ?_
  let z : FiniteVectors.orbitSpan (κ'.coind ι) v :=
    ⟨κ'.coind ι k v, FiniteVectors.action_mem_orbitSpan (κ'.coind ι) k v⟩
  change A z.val = ℓ (u.val k)
  rw [hL k]
  exact LinearMap.congr_fun hA z

/-- Pointwise range membership of compact slices suffices to lift a
normalized induced function through a compact Levi coefficient map. -/
def CompactInducedRangeFor (F : Type) [RCLike F] : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (π π' : Blocks F B) (s t : Fin B.length → ℂ)
    (q : (compactLeviProductRep π).IntertwiningMap (compactLeviProductRep π'))
    (f : inducedKFinite π' t),
    (∀ k, (compactRestrictionToCoindV π' t f).val k ∈ LinearMap.range q.toLinearMap) →
    ∃ g : inducedKFinite π s,
      Representation.coindMap (compactLeviInclusion B) q (compactRestrictionToCoindV π s g) =
        compactRestrictionToCoindV π' t f

set_option maxHeartbeats 3000000 in
theorem compactInducedRangeFor_of_extension (hExt : CompactSliceExtensionFor F) :
    CompactInducedRangeFor F := by
  intro N B π π' s t q f hf
  let I := compactLeviInclusion (F := F) B
  let v := compactRestrictionToCoindV π' t f
  have : CompactSpace (leviCompact F B) := compactSpace_leviCompact B
  obtain ⟨hfin, hweak⟩ := compactLeviProductAction F N B π
  obtain ⟨u, hq, hu, huc⟩ := compactLift_with_continuity I q hfin hweak v
    (compactRestriction_finite t f) hf (continuous_on_compactRestriction_orbit t f)
  let φ : CompactChart F B := fun k m => (u.val k).val m
  have hφ : CompactCovariantSlices π φ := by
    refine ⟨fun k => ?_, fun q k m => congrArg (fun z : kFiniteLeviProduct π => z.val m)
      (u.property q k)⟩
    rw [leviProduct_eq_leviSpan]
    exact leviSpan_mono (fun _ => inf_le_left)
      ((kFiniteLeviProduct_eq_leviSpan π).le (u.val k).property)
  have hc (m : B.Levi F) : Continuous fun k => φ k m :=
    huc ((LinearMap.proj m).comp (kFiniteLeviProduct π).subtype)
  let forget : (compactLeviProductRep π).coindV I →ₗ[ℂ] CompactChart F B :=
    { toFun := fun u k m => (u.val k).val m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      fun k : unitaryCompact F N => fun a => φ (a * k))) := by
    apply Submodule.finiteDimensional_of_le
      (S₂ := (FiniteVectors.orbitSpan ((compactLeviProductRep π).coind I) u).map forget)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨_, FiniteVectors.action_mem_orbitSpan _ k u, rfl⟩
  obtain ⟨g, hg⟩ := hExt N B π s φ hφ hc hφfin
  have hg' : compactRestrictionToCoindV π s g = u := by
    apply Subtype.ext
    funext k
    apply Subtype.ext
    exact congrFun hg k
  refine ⟨g, ?_⟩
  rw [hg']
  exact hq

/-- Compact induced range lifting for the real and complex systems. -/
def CompactInducedRangeStatement : Prop := CompactInducedRangeFor ℝ ∧ CompactInducedRangeFor ℂ

theorem compactInducedRange : CompactInducedRangeStatement :=
  ⟨compactInducedRangeFor_of_extension compactSliceExtension.1,
    compactInducedRangeFor_of_extension compactSliceExtension.2⟩

end Langlands.NormalizedIntertwining.Archimedean
