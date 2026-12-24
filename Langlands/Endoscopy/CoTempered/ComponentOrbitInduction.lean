import Langlands.Endoscopy.CoTempered.ComponentFixed
import Langlands.Representation.Induction.SmoothSplitStages

/-! # Passing from compact orbit comparison to a single induced piece -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support
open Langlands.Aubert.Twisted Langlands.Aubert.General Induction
universe g i r v u

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [LinearOrder ι]
    {D : IndexTwo H} (C : IndexTwo.TerminalData D ι) (s : Finset ι)
    (Y : Rep.{r} ℂ (C.P s))

local notation "π" => IsSemidirectDecomposition.projection (C.dec s)
local notation "ι₀" => Subgroup.inclusion (IsSemidirectDecomposition.levi_le (C.dec s))
local notation "N" => Subgroup.subgroupOf (C.U s) (C.P s)
local notation "K" => MonoidHom.ker (π)

/-- Identify the parabolic coefficient with ordinary coinvariants by the
kernel of the Levi projection. -/
def toNormal : (coinvariants C s Y).ρ.Equiv (Y.ρ.toCoinvariants K) where
  toLinearEquiv := Submodule.quotEquivOfEq _ _ (by
    have he : K = N := Subgroup.ext fun p => (C.dec s).projection_eq_one_iff p
    exact (Jacquet.Localization.relations_one Y.ρ N).trans
      (congrArg (Jacquet.relations Y.ρ) he.symm))
  isIntertwining' b := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Jacquet.Localization.mk_surjective Y.ρ N 1 x
    rfl

theorem toNormal_quotient (v : Y) :
    toNormal C s Y (quotient C s Y v) = Jacquet.mk Y.ρ K v := rfl

theorem normal_action (b : C.P s) (x : Jacquet.Coinvariants Y.ρ K) :
    Y.ρ.toCoinvariants K b x = Y.ρ.toCoinvariants K (ι₀ (π b)) x := by
  obtain ⟨v, rfl⟩ := Jacquet.mk_surjective Y.ρ K x
  let a := ι₀ (π b)
  let n : K := ⟨a⁻¹ * b, by
    change π (a⁻¹ * b) = 1
    rw [map_mul, map_inv, show π a = π b from (C.dec s).projection_levi _, inv_mul_cancel]⟩
  change Jacquet.mk Y.ρ K (Y.ρ b v) = Jacquet.mk Y.ρ K (Y.ρ a v)
  calc
    _ = Jacquet.mk Y.ρ K (Y.ρ a (Y.ρ n.val v)) := by
      rw [← Module.End.mul_apply, ← map_mul]
      simp only [n, mul_inv_cancel_left]
    _ = _ := congrArg (Y.ρ.toCoinvariants K a) (Jacquet.mk_apply_subgroup Y.ρ K n v)

variable {J : Subgroup (C.M s)} [CompactSpace (LeftQuotient J)]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ξ : Representation ℂ J V)
    (E : Representation.Equiv ((Y.ρ.toCoinvariants (C.dec s).projection.ker).comp
      (Subgroup.inclusion (C.dec s).levi_le)) (compactInduced J ξ))

/-- Extend a comparison on the Levi to the parabolic by inflation and
compactness of the quotient in the Levi. -/
def inflate : (coinvariants C s Y).ρ.Equiv ((smoothInduced J ξ).comp π) :=
  let e := E.trans ((compactInclusion J ξ).ofBijective
    (compactInclusion_bijective_of_compactSpace J ξ))
  (toNormal C s Y).trans {
    toLinearEquiv := e.toLinearEquiv
    isIntertwining' b := by
      apply LinearMap.ext
      intro x
      change e (Y.ρ.toCoinvariants K b x) = smoothInduced J ξ (π b) (e x)
      rw [normal_action]
      exact Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (π b) x }

variable {R : Subgroup H} (hR : R ≤ C.P s)
    (hJ : ∀ x : C.P s, x.val ∈ R ↔ (C.dec s).projection x ∈ J)
    (hc : Continuous (C.dec s).projection)

local notation "ξ₀" => MonoidHom.comp ξ (splitStagesProjection hR π hJ)

/-- The induced model after passing from the orbit to its Levi comparison
and flattening the two inductions. -/
def direct : (smoothInduced (C.P s) (coinvariants C s Y).ρ).Equiv (smoothInduced R ξ₀) :=
  (smoothInducedEquiv (C.P s) (inflate C s Y ξ E)).trans
    (smoothSplitStagesEquiv hR π hJ hc ι₀ (continuous_subtype_val.subtype_mk _)
      (fun l => (C.dec s).projection_levi l) ξ).symm

theorem direct_eval (f : SmoothFunctions (C.P s) (coinvariants C s Y).ρ) (x : H)
    (y : Y) (hy : eval (C.P s) _ f x = quotient C s Y y) :
    eval R ξ₀ (direct C s Y ξ E hR hJ hc f) x = eval J ξ (E (Jacquet.mk Y.ρ K y)).val 1 := by
  refine (smoothSplitStagesEquiv_symm_eval hR π hJ hc ι₀ (continuous_subtype_val.subtype_mk _)
    (fun l => (C.dec s).projection_levi l) ξ
    (smoothInducedEquiv (C.P s) (inflate C s Y ξ E) f) x).trans ?_
  rw [smoothInducedEquiv_eval, hy]
  rfl

include E hc in
/-- Compatibility at the identity of the compact model suffices for
the outside action on the induced grade. -/
theorem matches_of_direct (B : Module.End ℂ Y) (T : Module.End ℂ V)
    (hE : ∀ y : Y, eval J ξ (E (Jacquet.mk Y.ρ K (B y))).val 1 =
      T (eval J ξ (E (Jacquet.mk Y.ρ K y)).val 1))
    (F : Piece.{g,u} H) (e : (smoothInduced R ξ₀).Equiv F.obj.ρ)
    (he : ∀ f x, eval R ξ₀ (e.symm (F.op (e f))) x =
      T (eval R ξ₀ f (C.action.θ.symm x))) :
    Matches C s Y B F := by
  let d := direct C s Y ξ E hR hJ hc
  refine ⟨d.trans e, fun f k hk => ?_⟩
  apply e.symm.toLinearEquiv.injective
  change e.symm (e (d k)) = e.symm (F.op (e (d f)))
  rw [Representation.Equiv.symm_apply_apply]
  apply Induction.FiniteProductTensorBijective.smoothFunctions_ext
  intro x
  obtain ⟨y, hy, hb⟩ := hk x
  exact (direct_eval C s Y ξ E hR hJ hc k x (B y) hb).trans
    ((hE y).trans ((congrArg T
      (direct_eval C s Y ξ E hR hJ hc f _ y hy).symm).trans (he (d f) x).symm))

end Langlands.Endoscopy.CoTempered.ComponentEuler.Support
