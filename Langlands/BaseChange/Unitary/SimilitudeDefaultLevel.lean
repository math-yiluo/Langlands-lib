import Langlands.BaseChange.Unitary.SimilitudeProductLevels
import Langlands.Global.AdelicL2CommonLevel

/-! # Compact open product levels from finite adelic subgroups -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Filter Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]

local notation "V" => Langlands.Global.FinitePlace k
local notation "A" => AdelicGroupPoints k G
local notation "Af" => FiniteAdelicGroupPoints k G
local notation "Gv" => fun v : V => PlaceGroupPoints k G (Sum.inr v)
local notation "π" => finiteTensorProjection k G

open Langlands.Global.CoordinateCompactAssembly

/-- The images of an open finite adelic subgroup at the finite places. -/
def similitudeProjectedLevel (C : OpenSubgroup Af) (v : V) : OpenSubgroup (Gv v) where
  toSubgroup := finiteLocalImage C.toSubgroup v
  isOpen' := by
    apply Subgroup.isOpen_of_mem_nhds
    let e := (finite k G).comp (ofPlaceContinuous k G (.inr v))
    refine mem_of_superset ((C.isOpen.preimage e.continuous).mem_nhds
      (show e 1 ∈ C by rw [map_one]; exact C.one_mem)) ?_
    intro x hx
    refine ⟨e x, hx, ?_⟩
    change π v (finite k G (ofPlace k G (.inr v) x)) = x
    rw [finiteTensorProjection_finite, atPlace_ofPlace_same]

theorem isOpen_similitudeProjectedProduct (C : OpenSubgroup Af) :
    IsOpen (similitudeProductLevel (G := G) (similitudeProjectedLevel C)) := by
  let P : Subgroup Af := ⨅ v : V, (finiteLocalImage C.toSubgroup v).comap (π v).toMonoidHom
  have hP (x : Af) : x ∈ P ↔ ∀ v, π v x ∈ similitudeProjectedLevel C v :=
    Subgroup.mem_iInf
  have he : similitudeProductLevel (G := G) (similitudeProjectedLevel C) = (P : Set Af) :=
    Set.ext fun x => (hP x).symm
  rw [he]
  apply Subgroup.isOpen_of_mem_nhds
  exact mem_of_superset (C.isOpen.mem_nhds C.one_mem) fun x hx =>
    (hP x).mpr fun _ => ⟨x, hx, rfl⟩

theorem isCompact_similitudeProjectedProduct (C : OpenSubgroup Af) (hc : IsCompact (C : Set Af)) :
    IsCompact (similitudeProductLevel (G := G) (similitudeProjectedLevel C)) := by
  let K : ∀ i : Place k, Subgroup (PlaceGroupPoints k G i) := fun i =>
    match i with
    | .inl _ => ⊥
    | .inr v => finiteLocalImage C.toSubgroup v
  have hK : IsUniformlyIntegral k G K :=
    isUniformlyIntegral_of_le_finiteLocalImage (C := C.toSubgroup) hc (fun _ => le_rfl)
  have hcompact : ∀ i, IsCompact (K i : Set (PlaceGroupPoints k G i)) := by
    rintro (w | v)
    · exact (Set.finite_singleton 1).isCompact
    · exact isCompact_finiteLocalImage (C := C.toSubgroup) hc v
  let P := coordinateSubgroup (fun i => (atPlace k G i).toMonoidHom) K
  have hp : IsCompact (P : Set A) :=
    hK.compactProductLift.isCompact_coordinateSubgroup (fun _ _ h => ext_atPlace k G h) hcompact
  have he : similitudeProductLevel (G := G) (similitudeProjectedLevel C) =
      finite k G '' (P : Set A) := by
    ext x
    constructor
    · intro hx
      refine ⟨ofFinite k G x, ?_, finite_ofFinite k G x⟩
      rintro (w | v)
      · exact Subgroup.mem_bot.mpr (atPlace_inl_ofFinite x w)
      · exact hx v
    · rintro ⟨y, hy, rfl⟩ v
      rw [finiteTensorProjection_finite]
      exact hy (.inr v)
  rw [he]
  exact hp.image (finite k G).continuous

/-- Compactness of one product and openness of another imply local inclusion
away from finitely many places. -/
theorem eventually_le_similitudeProductLevel (J K : ∀ v, OpenSubgroup (Gv v))
    (hc : IsCompact (similitudeProductLevel (G := G) J))
    (ho : IsOpen (similitudeProductLevel (G := G) K)) :
    ∀ᶠ v in cofinite, J v ≤ K v := by
  filter_upwards [eventually_mem_similitudeProductLevel K ho
    (hc.image (ofFinite k G).continuous)] with v h x hx
  let b := finite k G (ofPlace k G (.inr v) x)
  have hb : b ∈ similitudeProductLevel (G := G) J := by
    intro w
    unfold b
    rw [finiteTensorProjection_finite]
    by_cases hw : w = v
    · subst w
      rwa [atPlace_ofPlace_same]
    · rw [atPlace_ofPlace_of_ne k G _ _ (fun h => hw (Sum.inr.inj h))]
      exact (J w).one_mem
  have hh := h _ ⟨b, hb, rfl⟩
  change π v b ∈ K v at hh
  unfold b at hh
  rwa [finiteTensorProjection_finite, atPlace_ofPlace_same] at hh

/-- Any two compact open product levels have the same factors almost everywhere. -/
theorem eventually_eq_similitudeProductLevel (J K : ∀ v, OpenSubgroup (Gv v))
    (hc : IsCompact (similitudeProductLevel (G := G) J))
    (ho : IsOpen (similitudeProductLevel (G := G) J))
    (hc' : IsCompact (similitudeProductLevel (G := G) K))
    (ho' : IsOpen (similitudeProductLevel (G := G) K)) :
    ∀ᶠ v in cofinite, J v = K v := by
  filter_upwards [eventually_le_similitudeProductLevel J K hc ho',
    eventually_le_similitudeProductLevel K J hc' ho] with v h h' using le_antisymm h h'

variable [LocallyOfFiniteType G.X.hom]

/-- An auxiliary product level for testing almost-everywhere assertions. -/
def similitudeDefaultLevel (v : V) : OpenSubgroup (Gv v) :=
  similitudeProjectedLevel (FiniteAdelicGroupPoints.compactOpenSubgroup k G) v

theorem isCompact_similitudeDefaultLevel (v : V) :
    IsCompact (similitudeDefaultLevel (G := G) v : Set (Gv v)) :=
  isCompact_finiteLocalImage
    (C := (FiniteAdelicGroupPoints.compactOpenSubgroup k G).toSubgroup)
    (FiniteAdelicGroupPoints.isCompact_compactOpenSubgroup k G) v

theorem isCompact_similitudeDefaultProduct :
    IsCompact (similitudeProductLevel (G := G) similitudeDefaultLevel) :=
  isCompact_similitudeProjectedProduct _ (FiniteAdelicGroupPoints.isCompact_compactOpenSubgroup k G)

theorem isOpen_similitudeDefaultProduct :
    IsOpen (similitudeProductLevel (G := G) similitudeDefaultLevel) :=
  isOpen_similitudeProjectedProduct (FiniteAdelicGroupPoints.compactOpenSubgroup k G)

end Langlands.BaseChange.Unitary
