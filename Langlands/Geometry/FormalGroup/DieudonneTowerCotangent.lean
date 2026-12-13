import Langlands.Geometry.FormalGroup.DieudonneReconstruct

/-! # Frobenius quotients and cotangent spaces of towers -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.FiniteDieudonneRealization

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k

private local instance : RingHomSurjective (WittVector.frobeniusEquiv p k).toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).surjective⟩

variable (A : DieudonneSystem p k)
private local instance : Module k A.limit.FrobeniusQuotient :=
  DieudonneModule.instModuleFrobeniusQuotient A.limit

/-- Evaluation induces a map on Frobenius quotients. -/
def onQuotient : A.limit.FrobeniusQuotient →ₗ[W] (A.M 1).FrobeniusQuotient :=
  (LinearMap.range A.limit.F).mapQ (LinearMap.range (A.M 1).F) (A.ev 1) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨A.ev 1 x, (A.ev_F 1 x).symm⟩)

theorem onQuotient_bijective : Function.Bijective (onQuotient A) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x, rfl⟩ := (LinearMap.range A.limit.F).mkQ_surjective z
    change (LinearMap.range (A.M 1).F).mkQ (A.ev 1 x) = 0 at hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz ⊢
    obtain ⟨y, hy⟩ := hz
    obtain ⟨t, rfl⟩ := A.ev_surjective 1 y
    have he : A.ev 1 (x - A.limit.F t) = 0 := by rw [map_sub, A.ev_F, hy, sub_self]
    rw [A.ev_eq_zero_iff, pow_one] at he
    obtain ⟨w, hw⟩ := he
    exact ⟨A.limit.V w + t, by rw [map_add, A.limit.FV, hw, sub_add_cancel]⟩
  · intro z
    obtain ⟨y, rfl⟩ := (LinearMap.range (A.M 1).F).mkQ_surjective z
    obtain ⟨x, rfl⟩ := A.ev_surjective 1 y
    exact ⟨(LinearMap.range A.limit.F).mkQ x, rfl⟩

/-- The residue field action on each quotient comes from the same Witt lifts. -/
def firstQuotient : A.limit.FrobeniusQuotient ≃ₗ[k] (A.M 1).FrobeniusQuotient :=
  LinearEquiv.ofBijective
    ({ toFun := onQuotient A
       map_add' := (onQuotient A).map_add
       map_smul' := by
        intro a x
        obtain ⟨b, hb⟩ := (Ideal.Quotient.mk_surjective
          ((WittVector.quotientPEquiv (p := p) (k := k)).symm a))
        change onQuotient A (a • x) = a • onQuotient A x
        have hs (y : A.limit.FrobeniusQuotient) : a • y = b • y := by
          let : Module (W ⧸ Ideal.span {(p : W)}) A.limit.FrobeniusQuotient :=
            ((Module.isTorsionBy_quotient_iff (LinearMap.range A.limit.F) (p : W)).mpr
              fun z => ⟨A.limit.V z, A.limit.FV z⟩).module
          change (WittVector.quotientPEquiv (p := p) (k := k)).symm a • y = _
          rw [← hb]
          rfl
        have ht (y : (A.M 1).FrobeniusQuotient) : a • y = b • y := by
          let : Module (W ⧸ Ideal.span {(p : W)}) (A.M 1).FrobeniusQuotient :=
            ((Module.isTorsionBy_quotient_iff (LinearMap.range (A.M 1).F) (p : W)).mpr
              fun z => ⟨(A.M 1).V z, (A.M 1).FV z⟩).module
          change (WittVector.quotientPEquiv (p := p) (k := k)).symm a • y = _
          rw [← hb]
          rfl
        rw [hs, ht, map_smul] } : A.limit.FrobeniusQuotient →ₗ[k] (A.M 1).FrobeniusQuotient)
    (onQuotient_bijective A)

variable (D : FiniteDieudonneRealization p k)

theorem integral_cotangent (hc : D.CompatibleWithCotangent)
    (ha : FinitePGroupScheme.AffineCotangentComparison p k) :
    D.integral.CompatibleWithCotangent := by
  obtain ⟨e, he⟩ := hc
  obtain ⟨u, hu⟩ := ha
  refine ⟨fun G => ((firstQuotient (D.system G)).trans (e (level G 1))).trans (u (level G 1)), ?_⟩
  intro G H f x
  let y := (D.system H).ev 1 x
  have h := he (level G 1) (level H 1) (f.app 1) y
  exact (congrArg (u (level G 1)) h).trans (hu (level G 1) (level H 1) (f.app 1) _)

end Langlands.FiniteDieudonneRealization
