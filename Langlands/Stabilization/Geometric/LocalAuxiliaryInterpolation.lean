import Langlands.Stabilization.Geometric.LocalAuxiliarySlices
import Langlands.Stabilization.Geometric.LocalIndividualEpsilon

/-! # Full central character for height-dependent stable rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise
set_option autoImplicit false

universe u v w s k

namespace Langlands.Stabilization.Geometric.AuxiliaryHeight.FullCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open AlgebraicGeometry.PointTopology
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  {B R : Type} [AddCommGroup B] [AddCommGroup R]
  {H : AuxiliaryHeight Y B} {D : HeightChart (rationalPoints Y.J) R}
  (Z : FullCentre Y) (h : H.HeightComparison D) {Ω : Set (Regular Y.φ)}
  {A : Type*} [AddCommGroup A] [Module ℂ A]
  {S : Submodule ℂ X.tests.Q} (I : Dist Y.tests →ₗ[ℂ] Dist X.tests)
  (q : B → A →ₗ[ℂ] S)
  (m : StableCompactModification Ω A H.orbital (fun p => H.eval p.val))
  {T : Set B}

/-- Compact support of the modified row over a set of heights. -/
def BoundedOver (T : Set B) : Prop :=
  ∀ f, ∃ K : Set H.fibres.T, IsCompact K ∧ ∀ p : Ω,
    H.height (H.parameter.index p.val) ∈ T →
    m.Shat f p ≠ 0 → H.parameter.index p.val ∈ K

include h in
theorem boundedOver_of_recursion (hc : Z.CompactFibres D) (t : HeightSection H.chart Z.lifts T)
    {Λ : Type w} [PartialOrder Λ] [Fintype Λ] {U V : Λ → Tests.{u,v}}
    {W : Type k} [Group W] [TopologicalSpace W]
    (P : CompactSystem U) (R' : StableSystem.{u,v,w,s,k} U V W)
    (J : Ω → ∀ G, (U G).Test →ₗ[ℂ] ℂ)
    (cI : Ω → CompactSystem.Row U ℂ)
    (hr : ∀ i, P.Recursion (J i) (cI i))
    (supp : Ω → Set (rationalPoints Y.J))
    (hs : ∀ i, ∀ x ∈ supp i, H.parameter.point x = H.parameter.index i.val)
    (hb : ∀ G, SupportedOnCompact Z.lifts supp fun i f => J i G f)
    (G : Λ) (test : A → (U G).Q)
    (he : ∀ f i, m.Shat f i = R'.stableIntegral (cI i) G (test f)) :
    BoundedOver m T := by
  have hi := CompactSystem.support P Z.lifts supp J cI hr hb
  have hv := (StableSystem.stableSupport R' Z.lifts supp cI hi G).1
  intro f
  obtain ⟨K, hk, hK⟩ := hv (test f)
  obtain ⟨L, hl, hp⟩ := Z.compact_parameters h hc t hk
  refine ⟨L, hl, fun i ht hn => hp _ ?_ ht⟩
  have hd : ¬Disjoint (supp i) (saturation Z.lifts K) := fun dis => hn ((he f i).trans (hK i dis))
  obtain ⟨x, hx, z, y, hy, heq⟩ := Set.not_disjoint_iff.mp hd
  exact ⟨x, ⟨z.val, z.property, y, hy, heq.symm⟩, hs i x hx⟩

variable [CharZero F] [TotallyDisconnectedSpace (rationalPoints Y.J)]

theorem compact_sliced (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres D)
    (t : HeightSection H.chart Z.lifts T) (g : H.GermsOn S I Ω)
    (row : ∀ f (p : Ω), m.Sr f p = H.rowAt I (fun b => q b f) p.val)
    (adm : ∀ f, m.Admissible f) (bound : BoundedOver m T)
    (reg : ∀ f, Z.RegularData Ω (H.rowAt I (fun b => q b f)))
    (hat : ∀ f (z : Z.lifts) (p : Ω),
      m.Shat f ⟨Z.shift z p.val, (reg f).shift_mem z p.val p.property⟩ =
        (Z.ζ z : ℂ)⁻¹ * m.Shat f p)
    (f : A) : ∃ u ∈ Z.compactOrbital h, ∀ p : Ω,
      H.eval p.val u = H.rowAt I (fun b => q b f) p.val + H.eval p.val (m.θM f) := by
  let E := fun p : Regular Y.φ => H.rowAt I (fun b => q b f) p + H.eval p (m.θM f)
  have hE (p : Ω) : E p.val = m.Shat f p :=
    (congrArg (· + H.eval p.val (m.θM f)) (row f p).symm).trans (m.add_eval_θM (adm f) p)
  let J := {p : Ω // H.height (H.parameter.index p.val) ∈ T}
  have hb : ∃ K : Set H.fibres.T, IsCompact K ∧ ∀ p : J,
      E p.val.val ≠ 0 → H.parameter.index p.val.val ∈ K := by
    obtain ⟨K, hk, hK⟩ := bound f
    exact ⟨K, hk, fun p hp => hK p.val p.property (fun eq => hp ((hE p.val).trans eq))⟩
  obtain ⟨y, hy⟩ := H.glue_slices I (fun b => q b f) g (m.θM f) (fun p : J => p.val) hb
  have he : Z.RegularData Ω E := by
    refine ⟨(reg f).shift_mem, fun z p hp => ?_⟩
    exact (hE ⟨_, (reg f).shift_mem z p hp⟩).trans ((hat f z ⟨p,hp⟩).trans
      (congrArg ((Z.ζ z : ℂ)⁻¹ * ·) (hE ⟨p,hp⟩).symm))
  have hy' : ∀ p ∈ Ω, H.chart.height p.val ∈ T → Y.tests.eval p y = E p := by
    intro p hp ht
    exact hy ⟨⟨p, hp⟩, by rw [H.factors] at ht; exact ht⟩
  obtain ⟨u, hu, hv⟩ := Z.realize_compact h smooth hc t he y hy'
  exact ⟨u, hu, fun p => hv p.val p.property⟩

set_option maxHeartbeats 600000 in
theorem exists_sliced (sep : Separates Y Ω) (smooth : IsLocallyConstant Z.ζ)
    (hc : Z.CompactFibres D) (t : HeightSection H.chart Z.lifts T) (g : H.GermsOn S I Ω)
    (row : ∀ f (p : Ω), m.Sr f p = H.rowAt I (fun b => q b f) p.val)
    (adm : ∀ f, m.Admissible f) (bound : BoundedOver m T)
    (reg : ∀ f, Z.RegularData Ω (H.rowAt I (fun b => q b f)))
    (hat : ∀ f (z : Z.lifts) (p : Ω),
      m.Shat f ⟨Z.shift z p.val, (reg f).shift_mem z p.val p.property⟩ =
        (Z.ζ z : ℂ)⁻¹ * m.Shat f p) :
    ∃ (c : A →ₗ[ℂ] Z.compactOrbital h) (ε : A →ₗ[ℂ] Z.orbital h),
      (∀ f, (c f).val = (ε f).val + m.θM f) ∧
      (∀ f (p : Ω), H.eval p.val (c f).val = m.Shat f p) ∧
      (∀ f p, H.eval p (ε f).val = H.rowAt I (fun b => q b f) p) ∧
      ∀ f (δ : stableGeom Y) b,
        δ.val ((ε f).val.val b) = I (H.heightPart b δ.val) (q b f).val := by
  choose u hu hv using Z.compact_sliced h I q m smooth hc t g row adm bound reg hat
  let a : A →ₗ[ℂ] H.orbital :=
    { toFun := fun f => u f - m.θM f
      map_add' := by
        intro f l
        apply H.ext_of_separates sep
        intro p
        simp only [map_add, map_sub, hv, add_sub_cancel_right, rowAt, Submodule.coe_add]
      map_smul' := by
        intro r f
        apply H.ext_of_separates sep
        intro p
        rw [map_sub, hv, add_sub_cancel_right, map_smul (H.eval p.val), map_sub, hv,
          add_sub_cancel_right]
        simp only [rowAt, map_smul, Submodule.coe_smul_of_tower, RingHom.id_apply] }
  have hr (f : A) (p : Ω) : H.eval p.val (a f) = H.rowAt I (fun b => q b f) p.val := by
    change H.eval p.val (u f - m.θM f) = _
    rw [map_sub, hv, add_sub_cancel_right]
  have ha (f : A) : a f ∈ Z.orbital h := by
    apply (Z.mem_orbital_iff h smooth (Z.compact_zero hc) _).mpr
    apply Z.equivariant_of_separates Ω sep
    intro z p
    exact (hr f ⟨_, (reg f).shift_mem z p.val p.property⟩).trans
      (((reg f).law z p.val p.property).trans (congrArg ((Z.ζ z : ℂ)⁻¹ * ·) (hr f p).symm))
  have hu' (f : A) : (a + m.θM) f = u f := sub_add_cancel _ _
  let c := (a + m.θM).codRestrict (Z.compactOrbital h) (fun f => (hu' f).symm ▸ hu f)
  refine ⟨c, a.codRestrict (Z.orbital h) ha, fun _ => rfl, ?_,
    fun f => H.extend_regular I _ sep g _ (hr f), fun f => H.extend_slices I _ sep g _ (hr f)⟩
  intro f p
  change H.eval p.val ((a + m.θM) f) = _
  rw [hu', hv, ← m.add_eval_θM (adm f) p, row]

end Langlands.Stabilization.Geometric.AuxiliaryHeight.FullCentre
