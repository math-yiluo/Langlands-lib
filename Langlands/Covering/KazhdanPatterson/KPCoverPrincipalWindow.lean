import Langlands.Covering.KazhdanPatterson.KPAffineSliceWindow
import Langlands.Covering.KazhdanPatterson.KPCoverSliceSaturation
import Langlands.BaseChange.SubgroupCharacter.SubgroupSemisimpleDescent
import Langlands.BaseChange.TwistedCharacter.TwistedSliceNeighborhood
import Langlands.BaseChange.TwistedCharacter.TwistedSlicePrincipalAveraging

/-! # Principal clopen neighborhoods in a central cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Function Set Filter _root_.Topology
open BaseChange HarmonicAnalysis.UnitConjugation
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

variable {F A R : Type*} [NontriviallyNormedField F] [ProperSpace F] [NormedRing R]
  [NormedAlgebra F R] [FiniteDimensional F R] [CompleteSpace R] [CommGroup A]
  (σ : CentralTwoCocycle Rˣ A) (D : LocalSplitData (projection σ)) (s : σ.Extension)

local notation "g" => projection σ s
local notation "α" => unitConjugationAlgEquiv (F := F) (projection σ s)
local notation "S" => adjointFixedAlgebra (unitConjugationAlgEquiv (F := F) (projection σ s))
local notation "H" => Subgroup.centralizer (Singleton.singleton s)
local notation "i" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (Subalgebra.val S)))

section Project

variable {V : Set (adjointFixedAlgebra (unitConjugationAlgEquiv (F := F) (projection σ s)))}
  (ℓ : V → σ.Extension)
  (hπ : ∀ x, (projection σ (ℓ x) : R) = 1 + x.val.val)

local notation "C" => groupSliceConjugation (kpTranslatedSlice s ℓ)

include hπ

omit [CompleteSpace R] [ProperSpace F] [FiniteDimensional F R] in
theorem range_projection_kpTranslatedSlice :
    range (projection σ ∘ C) = Units.val ⁻¹' conjugationSaturation (kpAffineSlice g '' V) := by
  have he (a : σ.Extension) (x : V) :
      (projection σ (C (a, x)) : R) = (projection σ a).val * kpAffineSlice g x.val *
        ((projection σ a)⁻¹).val := by
    simp only [groupSliceConjugation, kpTranslatedSlice, map_mul, map_inv, Units.val_mul,
      hπ, kpAffineSlice]
  ext u
  rw [mem_preimage, mem_conjugationSaturation_iff]
  constructor
  · rintro ⟨⟨a, x⟩, rfl⟩
    exact ⟨projection σ a, _, ⟨x.val, x.property, rfl⟩, (he a x).symm⟩
  · rintro ⟨b, _, ⟨x, hx, rfl⟩, hb⟩
    obtain ⟨a, rfl⟩ := projection_surjective σ b
    exact ⟨(a, ⟨x, hx⟩), Units.ext ((he a ⟨x, hx⟩).trans hb)⟩

theorem isOpenMap_projection_kpTranslatedSlice (hV : V ⊆ adjointConjugationDomain α)
    (ho : IsOpen V) :
    letI : TopologicalSpace σ.Extension := D.topology
    IsOpenMap (projection σ ∘ C) := by
  let : TopologicalSpace σ.Extension := D.topology
  have he : projection σ ∘ C = (Homeomorph.mulRight g) ∘
      twistedSliceConjugation α hV ∘ Prod.map (projection σ) id := by
    funext ⟨a, x⟩
    let y := inclusion hV x
    let t := adjointSliceUnit α y
    have hmap (u : Rˣ) : Units.map (α).toMonoidHom u = g * u * g⁻¹ := Units.ext rfl
    have hf : g * t * g⁻¹ = t := (hmap t).symm.trans (adjointSliceUnit_fixed α y)
    have ht : g * t = t * g := mul_inv_eq_iff_eq_mul.mp hf
    have hx : projection σ (ℓ x) = t := Units.ext ((hπ x).trans (adjointSliceUnit_val α y).symm)
    change projection σ (a * (s * ℓ x) * a⁻¹) =
      projection σ a * t * (Units.map (α).toMonoidHom (projection σ a))⁻¹ * g
    rw [map_mul, map_mul, map_mul, map_inv, hx, hmap, ht]
    group
  rw [he]
  exact (Homeomorph.mulRight g).isOpenMap.comp ((isOpenMap_twistedSliceConjugation α hV ho).comp
    (D.isOpenMap_projection.prodMap (Homeomorph.refl V).isOpenMap))

end Project

/-- A clopen principal slice through `s`, retaining the projected affine formula
and the intertwiner condition for comparing regular elements. -/
structure KPPrincipalWindow where
  domain : Set S
  clopen : IsClopen domain
  zero_mem : (0 : S) ∈ domain
  inv : ∀ u : Sˣ, ∀ x ∈ domain, conjugationHomeomorph u x ∈ domain
  lift : domain → σ.Extension
  projects : ∀ x, (projection σ (lift x) : R) = 1 + x.val.val
  lift_zero : lift ⟨0, zero_mem⟩ = 1
  transport : ∀ x y : domain, ∀ r : R,
    r * kpAffineSlice g x.val = kpAffineSlice g y.val * r → r ∈ S
  continuous_lift : @Continuous domain σ.Extension _ D.topology lift
  open_map : letI : TopologicalSpace σ.Extension := D.topology
             IsOpenMap (groupSliceConjugation (kpTranslatedSlice s lift))
  clopen_range : @IsClopen σ.Extension D.topology (kpSliceSaturation s lift)
  fibers : ∀ a b, groupSliceConjugation (kpTranslatedSlice s lift) a =
      groupSliceConjugation (kpTranslatedSlice s lift) b ↔
    ∃ h : H, b = (a.1 * h.val, conjugationHomeomorphOn domain inv
      (kpCentralizerUnits (F := F) σ s h)⁻¹ a.2)

variable [IsUltrametricDist F] [PerfectField F] [Nontrivial R] [IsSemisimpleRing R]

/-- An equivariant local lift of `1 + x` gives a clopen principal slice at a
semisimple unit with semisimple adjoint action. -/
theorem exists_kpPrincipalWindow (hg : (Algebra.lmul F R (g : R)).IsSemisimple)
    (hα : Module.End.IsSemisimple (α).toLinearMap)
    {U : Set S} (hU : IsOpen U) (h0 : (0 : S) ∈ U)
    (hi : ∀ u : Sˣ, ∀ x ∈ U, conjugationHomeomorph u x ∈ U)
    (ℓ : U → σ.Extension) (hc : @Continuous U σ.Extension _ D.topology ℓ)
    (hπ : ∀ x, (projection σ (ℓ x) : R) = 1 + x.val.val)
    (hz : ℓ ⟨0, h0⟩ = 1)
    (he : ∀ (u : Sˣ) (a : σ.Extension), projection σ a = i u →
      ∀ x, ℓ (conjugationHomeomorphOn U hi u x) = a * ℓ x * a⁻¹) :
    Nonempty (KPPrincipalWindow (F := F) σ D s) := by
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨W, hW, h0W, hWd, hWi, ht⟩ := exists_twistedSliceNeighborhood α hα
  obtain ⟨V, hV, h0V, hv, hVi, hsat⟩ := exists_kpAffineSlice_window g hg
    ((hU.inter hW).mem_nhds ⟨h0, h0W⟩) (fun u x hx => ⟨hi u _ hx.1, hWi u _ hx.2⟩)
  let j : V → U := inclusion (hv.trans inter_subset_left)
  let k := ℓ ∘ j
  have hkc : Continuous k := hc.comp (continuous_inclusion _)
  have hkp (x : V) : (projection σ (k x) : R) = 1 + x.val.val := hπ (j x)
  have hke (u : Sˣ) (a : σ.Extension) (ha : projection σ a = i u) (x : V) :
      k (conjugationHomeomorphOn V hVi u x) = a * k x * a⁻¹ := he u a ha (j x)
  have hcomm (x : S) : (g : R) * (1 + x.val) = (1 + x.val) * (g : R) := by
    have hx : (g : R) * x.val * (g⁻¹).val = x.val := x.property
    have hx' : (g : R) * x.val = x.val * (g : R) := by
      simpa [mul_assoc] using congrArg (· * (g : R)) hx
    rw [mul_add, add_mul, mul_one, one_mul, hx']
  have htr (x y : V) (r : R)
      (hr : r * ((g : R) * (1 + x.val.val)) = ((g : R) * (1 + y.val.val)) * r) : r ∈ S := by
    apply ht _ (hv x.property).2 _ (hv y.property).2 r
    rw [hcomm, hcomm y.val] at hr
    rw [unitConjugationAlgEquiv_apply]
    simpa [mul_assoc] using congrArg (· * (g⁻¹).val) hr
  have hop := isOpenMap_projection_kpTranslatedSlice σ D s k hkp
    (fun _ hx => hWd (hv hx).2) hV.isOpen
  have hclosed : IsClosed (range (projection σ ∘ groupSliceConjugation (kpTranslatedSlice s k))) := by
    rw [range_projection_kpTranslatedSlice σ s k hkp]
    exact hsat.isClosed.preimage Units.continuous_val
  exact ⟨⟨V, hV, h0V, hVi, k, hkp, hz, htr, hkc,
    isOpenMap_kpTranslatedSlice_conjugation σ D s k hkc hop,
    isClopen_kpSliceSaturation σ D s k hVi hkp hke htr hclosed hkc hop,
    kpTranslatedSlice_fibers σ s k hVi hkp hke htr⟩⟩

end Langlands.KazhdanPatterson
