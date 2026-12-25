import Langlands.Stabilization.Local.WeightedReal.KRealGerms

/-! # Descent of the measured geometric pairing to regular germs -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

open KOrbital

variable {K : MW.KSpace} (C : KOrbital.Data K) (O : Set K.points)
  (f : KOrbital.I C ⊗[ℂ] Mes C)

private theorem component_vanish (hf : kRegularValues C f ∈ kRegularNull C O)
    (d : geomOver C O) (i : K.family.Index) :
    (split C O d i).val (equiv C (testCoord C (KOrbital.I C) f) i) = 0 := by
  let _ := (C i).affine
  let _ := (C i).affineHom
  let _ := (C i).finiteType
  let _ := (C i).norm
  let _ := (C i).normedSpace
  let _ := (C i).charts
  let _ := (C i).lie
  obtain ⟨q, hs, _, hi, hz, he⟩ := hf i
  let A := (C i).orbital
  let u := equiv C (testCoord C (KOrbital.I C) f) i
  have hc : A.Cutoffs (q ⁻¹' {0})
      (ArchIntegrals.near (fun p : Regular (K.θ i) => q p.val) {0}) :=
    ArchIntegrals.invariant_cutoffs (C i).D (C i).M (C i).V (C i).h
      q hs hi {0} isClosed_singleton
  have hu : u ∈ (A.away (q ⁻¹' {0})).map A.tests.classOf := by
    rw [hc.map_away]
    change ∀ᶠ p in ArchIntegrals.near (fun p : Regular (K.θ i) => q p.val) {0},
      A.tests.eval p u = 0
    refine ⟨Set.Iio 1, by rw [nhdsSet_singleton]; exact Iio_mem_nhds zero_lt_one, ?_⟩
    intro p hp
    exact (KOrbital.eval C (testCoord C (KOrbital.I C) f) i p).symm.trans (he p hp)
  have hd : (split C O d i).val ∈ A.supported (q ⁻¹' {0}) := by
    apply A.supported_mono (S := overSemisimple (K.θ i) (part O i))
      (fun x hx => hz x hx)
    exact (split C O d i).property.2
  obtain ⟨v, hv, hvu⟩ := hu
  change (split C O d i).val u = 0
  rw [← hvu]
  exact hd v hv

private theorem pairing_vanish (hf : kRegularValues C f ∈ kRegularNull C O)
    (d : geomOver C O ⊗[ℂ] DualMes C) : kLocalPairing C O d f = 0 := by
  let _ := K.family.finite
  let _ := Fintype.ofFinite K.family.Index
  let e := distCoord C ↥(geomOver C O) d
  change e.val (testCoord C (KOrbital.I C) f) = 0
  rw [← sum_split C O e]
  exact Finset.sum_eq_zero fun i _ => component_vanish C O f hf e i

theorem kRealGerms : KRealGermsStatement := by
  intro K C O
  constructor
  · intro f g h d
    rw [← sub_eq_zero, ← map_sub]
    exact pairing_vanish C O (f - g) (by rw [map_sub]; exact h) d
  let P := (kRegularGerm C O).rangeRestrict
  let B := (kLocalPairing C O).flip
  have hP : Function.Surjective P := by
    rintro ⟨_, f, rfl⟩
    exact ⟨f, rfl⟩
  have hker : LinearMap.ker P ≤ LinearMap.ker B := by
    intro f hf
    have he : kRegularGerm C O f = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hf)
    have hz : kRegularValues C f ∈ kRegularNull C O :=
      (Submodule.Quotient.mk_eq_zero _).mp he
    apply LinearMap.mem_ker.mpr
    exact LinearMap.ext (pairing_vanish C O f hz)
  let T := P.liftOfSurjective hP ⟨B, hker⟩
  have hT (f) : T (P f) = B f := LinearMap.equivOfSurjective_apply hP hker
  refine ⟨T, ⟨fun f d => DFunLike.congr_fun (hT f) d, ?_⟩, ?_⟩
  · intro f n d m
    have hp := pairing_tmul C (D := ↥(geomOver C O)) (V := KOrbital.I C)
      ((KOrbital.invariant C).pairMap (geomOver C O)) d m f n
    exact (DFunLike.congr_fun (hT (f ⊗ₜ[ℂ] n)) (d ⊗ₜ[ℂ] m)).trans hp
  · intro U hU
    apply LinearMap.ext
    intro u
    obtain ⟨f, rfl⟩ := hP u
    exact (LinearMap.ext (hU.1 f)).trans (hT f).symm

end Langlands.Stabilization.Local.WeightedReal
