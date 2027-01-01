import Langlands.Stabilization.Geometric.LocalTransferSlices

/-! # Interpolating stable linear forms with local compact representatives -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.AuxiliaryHeight

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted
open AlgebraicGeometry.PointTopology HarishChandraSchwartz TraceFormula.Ordinary
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {Y : StableSpace k} {B : Type} [AddCommGroup B]
  (H : AuxiliaryHeight Y B) {Ω : Set (Regular Y.φ)}

/-- Restriction of a linear form on stable geometric arguments to regular evaluations. -/
def atRegular (l : Module.Dual ℂ (stableGeom Y)) (p : Regular Y.φ) : ℂ :=
  l ⟨Y.tests.eval p, eval_mem_stableGeom H.fibres p⟩

theorem pairing_fibre (u : H.orbital) {c : H.fibres.T} (δ : stableGeom Y)
    (hd : δ.val ∈ geometricAt Y.tests (classFilter H.parameter.index c)) :
    H.pairing δ u = δ.val (u.val (H.height c)) :=
  finsum_eq_single (fun b => δ.val (u.val b)) (H.height c) (H.wrong_height u hd)

theorem pairing_representatives (u : H.orbital) :
    H.HasHeightRepresentatives (H.pairing.flip u) := by
  intro b
  refine ⟨u.val b, ?_⟩
  rintro c δ hd rfl
  exact (H.pairing_fibre u δ hd).symm

/-- A single compact class gives both the singular values on a parameter
fibre and the regular values near it on the specified locus. -/
def HasLocalRepresentatives (Ω : Set (Regular Y.φ)) (l : Module.Dual ℂ (stableGeom Y)) : Prop :=
  ∀ c : H.fibres.T, ∃ x : Y.tests.Q,
    (∀ δ : stableGeom Y, δ.val ∈ geometricAt Y.tests (classFilter H.parameter.index c) →
      δ.val x = l δ) ∧
    ∀ᶠ p in classFilter H.parameter.index c, p ∈ Ω → Y.tests.eval p x = H.atRegular l p

variable {H} {l l' : Module.Dual ℂ (stableGeom Y)}

theorem HasHeightRepresentatives.localize (hl : H.HasHeightRepresentatives l)
    (Ω : Set (Regular Y.φ)) : H.HasLocalRepresentatives Ω l := by
  intro c
  obtain ⟨x, hx⟩ := hl (H.height c)
  refine ⟨x, fun δ hd => hx c δ hd rfl, ?_⟩
  filter_upwards [(H.loc.eventually_eq c).comap H.parameter.index] with p hp _
  exact hx _ ⟨_, eval_mem_stableGeom H.fibres p⟩
    (eval_mem_geometricAt (q := H.parameter.index) p) hp

namespace HasLocalRepresentatives

theorem add (hl : H.HasLocalRepresentatives Ω l) (hl' : H.HasLocalRepresentatives Ω l') :
    H.HasLocalRepresentatives Ω (l + l') := by
  intro c
  obtain ⟨x, hx, hr⟩ := hl c
  obtain ⟨y, hy, hs⟩ := hl' c
  refine ⟨x + y, fun δ hd => by rw [map_add, hx δ hd, hy δ hd]; rfl, ?_⟩
  filter_upwards [hr, hs] with p h k hp
  rw [map_add, h hp, k hp]
  rfl

theorem of_germsOn {X : SourceSpace k} {S : Submodule ℂ X.tests.Q}
    {A : Type*} [AddCommGroup A] [Module ℂ A] (q : B → A →ₗ[ℂ] S)
    {U : stableGeom Y →ₗ[ℂ] Dist X.tests} {I : Dist Y.tests →ₗ[ℂ] Dist X.tests}
    (eq : ∀ δ, U δ = I δ.val) (g : H.GermsOn S I Ω) (f : A) :
    H.HasLocalRepresentatives Ω ((H.byStableHeight q U).flip f) := by
  intro c
  obtain ⟨x, hx, hr⟩ := g (q (H.height c) f) c
  refine ⟨x, fun δ hd => ?_, ?_⟩
  · change δ.val x = H.byStableHeight q U δ f
    rw [H.byStableHeight_fibre _ _ δ hd, eq]
    exact hx _ hd
  · filter_upwards [hr, (H.loc.eventually_eq c).comap H.parameter.index] with p hp hy hΩ
    change H.height (H.parameter.index p) = H.height c at hy
    let δ : stableGeom Y := ⟨_, eval_mem_stableGeom H.fibres p⟩
    change Y.tests.eval p x = H.byStableHeight q U δ f
    rw [H.byStableHeight_fibre _ _ δ (eval_mem_geometricAt (q := H.parameter.index) p), eq, hy]
    exact hp hΩ

/-- Separation on regular points detects the full linear form, even at singular fibres. -/
theorem extend (hl : H.HasLocalRepresentatives Ω l) (sep : Separates Y Ω)
    (u : H.orbital) (hu : ∀ p ∈ Ω, H.eval p u = H.atRegular l p)
    (δ : stableGeom Y) : H.pairing δ u = l δ := by
  refine H.induction_fibre (fun d => H.pairing d u = l d) δ ?_ ?_ ?_
  · intro c d hd
    obtain ⟨x, hx, hr⟩ := hl c
    rw [H.pairing_fibre u d hd, ← hx d hd]
    apply H.germ_eq sep c _ d.val hd
    filter_upwards [H.eventually_slice u c, hr] with p hpu hp hΩ
    exact hpu.trans ((hu p hΩ).trans (hp hΩ).symm)
  · simp
  · intro x y hx hy
    rw [map_add, LinearMap.add_apply, hx, hy, map_add]

theorem glue (hl : H.HasLocalRepresentatives Ω l) {J : Type*} (r : J → Ω)
    (bound : ∃ K : Set H.fibres.T, IsCompact K ∧ ∀ j,
      H.atRegular l (r j).val ≠ 0 → H.parameter.index (r j).val ∈ K) :
    ∃ y : Y.tests.Q, ∀ j, Y.tests.eval (r j).val y = H.atRegular l (r j).val := by
  refine glueEvaluations (fun j => H.parameter.index (r j).val)
    (fun j => Y.tests.eval (r j).val) (fun {_} h => H.parameter.project h)
    (fun h x j _ => H.parameter.eval_project h x (r j).val) _ bound ?_
  intro c
  obtain ⟨x, -, hx⟩ := hl c
  obtain ⟨U, hu, ho, hc⟩ := eventually_nhds_iff.mp (eventually_comap.mp hx)
  exact ⟨U, hc, ho, x, fun j hj => hu _ hj (r j).val rfl (r j).property⟩

end HasLocalRepresentatives

namespace FullCentre

variable [CharZero k] [TotallyDisconnectedSpace (rationalPoints Y.J)]
  {R : Type} [AddCommGroup R] {D : HeightChart (rationalPoints Y.J) R}
  (Z : FullCentre Y) (h : H.HeightComparison D) {T : Set B}
  {A : Type*} [AddCommGroup A] [Module ℂ A]

/-- A linear family with local representatives and compact support over a
height section is represented by compact classes modulo the full centre,
provided the regular values transform by the central character. -/
theorem interpolate_forms (l : A →ₗ[ℂ] Module.Dual ℂ (stableGeom Y))
    (sep : Separates Y Ω) (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres D)
    (sec : HeightSection H.chart Z.lifts T)
    (rep : ∀ f, H.HasLocalRepresentatives Ω (l f))
    (reg : ∀ f, Z.RegularData Ω (H.atRegular (l f)))
    (bound : ∀ f, ∃ K : Set H.fibres.T, IsCompact K ∧ ∀ p : Ω,
      H.height (H.parameter.index p.val) ∈ T → H.atRegular (l f) p.val ≠ 0 →
        H.parameter.index p.val ∈ K) :
    ∃ c : A →ₗ[ℂ] Z.compactOrbital h, ∀ f δ, H.pairing δ (c f).val = l f δ := by
  have step (f : A) : ∃ u : Z.compactOrbital h, ∀ δ, H.pairing δ u.val = l f δ := by
    let J := {p : Ω // H.height (H.parameter.index p.val) ∈ T}
    obtain ⟨K, hk, hK⟩ := bound f
    obtain ⟨y, hy⟩ := (rep f).glue (fun j : J => j.val)
      ⟨K, hk, fun j => hK j.val j.property⟩
    have hy' : ∀ p ∈ Ω, H.chart.height p.val ∈ T → Y.tests.eval p y = H.atRegular (l f) p := by
      intro p hp ht
      rw [H.factors] at ht
      exact hy ⟨⟨p,hp⟩,ht⟩
    obtain ⟨u, hu, hv⟩ := Z.realize_compact h smooth hc sec (reg f) y hy'
    exact ⟨⟨u,hu⟩, (rep f).extend sep u hv⟩
  choose u hu using step
  refine ⟨{ toFun := u, map_add' := ?_, map_smul' := ?_ }, hu⟩
  · intro f g
    apply Subtype.ext
    apply H.pairing_ext
    intro δ
    rw [Submodule.coe_add, map_add, hu, hu, hu, map_add, LinearMap.add_apply]
  · intro r f
    apply Subtype.ext
    apply H.pairing_ext
    intro δ
    simp only [Submodule.coe_smul_of_tower, map_smul, hu, LinearMap.smul_apply,
      RingHom.id_apply]

end FullCentre
end Langlands.Stabilization.Geometric.AuxiliaryHeight
