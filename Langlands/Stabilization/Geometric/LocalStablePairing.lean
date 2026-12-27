import Langlands.Stabilization.Geometric.LocalAuxiliaryCuspidal
import Langlands.Stabilization.Geometric.LocalDenseGerms

/-! # Pairing stable geometric distributions with almost compact orbital functions -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.AuxiliaryHeight

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {Y : StableSpace k} {B : Type} [AddCommGroup B]
  (H : AuxiliaryHeight Y B)

theorem finite_slices (δ : stableGeom Y) (u : H.orbital) :
    Function.HasFiniteSupport (fun b => δ.val (u.val b)) := by
  obtain ⟨S, hs, hS⟩ := geom_has_finite_support (rationalTwist Y.θ) Y.E.project H.parameter
    H.fibres.Q.value (fun _ => rfl) H.fibres.invariant δ.property
  rw [H.parameter.supported_eq_sum hs] at hS
  have hm : δ.val ∈ ⨆ c, geometricAt Y.tests (classFilter H.parameter.index c) :=
    (iSup_le fun c => iSup_le fun _ => le_iSup
      (fun c => geometricAt Y.tests (classFilter H.parameter.index c)) c) hS
  refine Submodule.iSup_induction (fun c => geometricAt Y.tests (classFilter H.parameter.index c))
    (motive := fun d => Function.HasFiniteSupport (fun b => d (u.val b))) hm ?_ ?_ ?_
  · intro c d hd
    apply (finite_singleton (H.height c)).subset
    intro b hb
    exact of_not_not fun hn => hb (H.wrong_height u hd b hn)
  · simp [Function.HasFiniteSupport]
  · exact fun _ _ hd he => hd.add he

/-- The action of a stable geometric distribution on an almost compact
orbital class is bilinear, with a finite sum over heights. -/
def pairing : stableGeom Y →ₗ[ℂ] Module.Dual ℂ H.orbital where
  toFun δ :=
    { toFun := H.value δ.val
      map_add' := by
        intro u v
        simp only [value, Submodule.coe_add, Pi.add_apply, map_add]
        exact finsum_add_distrib (H.finite_slices δ u) (H.finite_slices δ v)
      map_smul' := by
        intro a u
        simp only [value, Submodule.coe_smul_of_tower, Pi.smul_apply, map_smul,
          RingHom.id_apply, smul_finsum] }
  map_add' := by
    intro δ d
    exact LinearMap.ext fun u => finsum_add_distrib (H.finite_slices δ u) (H.finite_slices d u)
  map_smul' := by
    intro a δ
    apply LinearMap.ext
    intro u
    change (∑ᶠ b, a • δ.val (u.val b)) = a • ∑ᶠ b, δ.val (u.val b)
    rw [smul_finsum]

theorem pairing_eval (p : Y.tests.Index) (u : H.orbital) :
    H.pairing ⟨Y.tests.eval p, eval_mem_stableGeom H.fibres p⟩ u = H.eval p u := by
  classical
  let b := H.height (H.parameter.index p)
  change (∑ᶠ y, Y.tests.eval p (u.val y)) = _
  refine (finsum_eq_single _ b ?_).trans ((H.eval_slice u b p).trans (ite_eq_left rfl))
  exact fun y hy => (H.eval_slice u y p).trans (ite_eq_right hy.symm)

theorem pairing_ext [CharZero k] {u v : H.orbital}
    (he : ∀ δ, H.pairing δ u = H.pairing δ v) : u = v := by
  apply H.ext_of_separates (separates_of_dense dense_univ)
  intro p
  exact (H.pairing_eval p.val u).symm.trans ((he _).trans (H.pairing_eval p.val v))

variable {X : SourceSpace k} {S : Submodule ℂ X.tests.Q} {T : Submodule ℂ H.orbital}
  {U : stableGeom Y →ₗ[ℂ] Dist X.tests}

/-- Evaluation against every stable geometric argument, on a specified
test subspace and with a specified orbital target. -/
def RepresentsStableRow (U : stableGeom Y →ₗ[ℂ] Dist X.tests) (ε : S →ₗ[ℂ] T) : Prop :=
  ∀ f : S, ∀ δ : stableGeom Y, H.pairing δ (ε f).val = U δ f.val

variable {H} {ε ε' : S →ₗ[ℂ] T}

theorem RepresentsStableRow.unique [CharZero k] (a : H.RepresentsStableRow U ε) (b : H.RepresentsStableRow U ε') : ε = ε' :=
  LinearMap.ext fun f => Subtype.ext (H.pairing_ext fun δ => (a f δ).trans (b f δ).symm)

theorem representsStableRow_iff_basis {J : Type*} (b : Module.Basis J ℂ (stableGeom Y)) :
    H.RepresentsStableRow U ε ↔ ∀ f : S, ∀ j, H.value (b j).val (ε f).val = U (b j) f.val := by
  refine ⟨fun a f j => a f (b j), fun a f δ => ?_⟩
  have he : H.pairing.flip (ε f).val = U.flip f.val := b.ext (fun i => a f i)
  exact LinearMap.congr_fun he δ

theorem representsStableRow_zero (h : U = 0) : H.RepresentsStableRow U (0 : S →ₗ[ℂ] T) := by
  intro f δ
  rw [h]
  exact map_zero (H.pairing δ)

theorem RepresentsStableRow.eq_zero [CharZero k] (a : H.RepresentsStableRow U ε) (h : U = 0) :
    ε = 0 := a.unique (representsStableRow_zero h)

theorem RepresentsStableRow.comp {E : Type*} [AddCommGroup E] [Module ℂ E]
    (a : H.RepresentsStableRow U ε) (q : E →ₗ[ℂ] S) (f : E) (δ : stableGeom Y) :
    H.value δ.val ((ε.comp q) f).val = U δ (q f).val := a (q f) δ

end Langlands.Stabilization.Geometric.AuxiliaryHeight
