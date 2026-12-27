import Langlands.Endoscopy.Weighted.PairedMonodromy
import Langlands.Endoscopy.Weighted.PairedGenericAction
import Langlands.Endoscopy.Weighted.DiagonalLiftDegree
import Langlands.Endoscopy.Weighted.DiagonalLocalLift

/-! # A common finite lift for a paired diagonal section -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard RootInduction
open scoped ValuativeRel
open private PairedPoint.rational_apply from Langlands.Endoscopy.Weighted.PairedToralJets
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 17000

universe u
variable {Γ : Type*} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
    {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {p : ℕ} [Fact p.Prime]

namespace ToralGaloisAction.Partner
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {π : Gal(L/K) →* Γ}
    {X : ToralPoint A L} {T : ToralGaloisAction (ρ.first.comp π) M.first X} (U : T.Partner)

private theorem one_of_rational {D : BasedDatum} (a : D.X ≃ₗ[ℤ] D.X)
    (h : ∀ x, a.baseChange ℤ ℚ _ _ x = x) : a = 1 := by
  ext x
  apply (show Function.Injective (ratMap D.X) from Module.Flat.tensorProduct_mk_injective ℤ D.X ℚ)
  rw [PairedPoint.rational_apply, h]
  rfl

theorem action_eq_one (σ : Gal(L/K)) : U.descent.action σ = 1 ↔ T.action σ = 1 := by
  constructor
  · intro hb
    apply one_of_rational (D := A)
    intro x
    obtain ⟨x, rfl⟩ := ψ.pull.surjective x
    rw [U.compat, hb, LinearEquiv.baseChange_one]
    rfl
  · intro ha
    apply one_of_rational (D := B)
    intro x
    apply ψ.pull.injective
    rw [← U.compat, ha, LinearEquiv.baseChange_one]
    rfl

end ToralGaloisAction.Partner

namespace PairedCut
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ}
    {r : ℕ} [NeZero r] (D : (trivial M.levi₁).DiagonalModel π r)

/-- A finite lift of the first diagonal section together with its regular
partner on the same splitting extension of the cover field. -/
structure JointLift (x : Fin (Module.finrank ℤ A.X) → D.twist.P.Pair) where
  fields : D.twist.P.FunctionFields true
  first : D.FiniteLift fields.F fields.E x
  second : ToralGaloisAction.Partner (M := M) first.lift.descent

namespace JointLift
variable {D} {x : Fin (Module.finrank ℤ A.X) → D.twist.P.Pair}
    {Z : ToralPoint A (SeparableClosure F)} {a m : ℕ} {J : D.Jet Z a}

theorem nonempty [CharP F p] (hp : ψ.LatticeCompatible p)
    (hw : ¬ p ∣ Nat.card A.datum.weylGroup) (hx : J.Sections m x) : Nonempty (JointLift D x) := by
  have : CharP D.k p := (algebraMap D.k F).charP (algebraMap D.k F).injective p
  have hW : IsUnit (Nat.card A.datum.weylGroup : D.k) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff D.k p]
  let C := D.twist.P.functionFields true
  obtain ⟨G⟩ := D.finiteLift_nonempty C hW J hx
  have : CharP G.T p := charP_of_injective_algebraMap (algebraMap D.k G.T).injective p
  obtain ⟨H⟩ := ToralGaloisAction.partner_nonempty (M := M) G.lift.descent hp hw G.lift.regular
  exact ⟨⟨C, G, H⟩⟩

variable (G : JointLift D x)

theorem faithful_second (τ : Gal(G.first.T/G.fields.F))
    (ht : G.second.descent.action τ = 1)
    (he : ∀ y : G.fields.E, τ (algebraMap G.fields.E G.first.T y) = algebraMap G.fields.E G.first.T y) :
    τ = 1 := G.first.faithful τ ((G.second.action_eq_one τ).mp ht) he

omit [Fact p.Prime] in
theorem degree_unit [CharP F p] (hw : ¬ p ∣ Nat.card A.datum.weylGroup) :
    IsUnit (Nat.card Gal(G.first.T/G.fields.F) : D.k) := by
  have : CharP D.k p := (algebraMap D.k F).charP (algebraMap D.k F).injective p
  apply G.first.galois_order_unit
  rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff D.k p]

local notation "Ω" => SeparableClosure F
local notation "ι" => D.twist.localExtensionAlg true G.fields.F G.fields.E G.first.T

/-- The second local vector at the retained branch. -/
def localSecond : ToralPoint B Ω :=
  (ι).toRingHom.toAddMonoidHom.toIntLinearMap.comp G.second.vector

theorem local_paired : PairedPoint ψ G.first.lift.localVector G.localSecond :=
  fun a b h => congrArg (ι) (G.second.paired a b h)

/-- Restriction of the second global character action at that branch. -/
def localSecondAction : ToralGaloisAction (ρ.second.comp π.proj) M.second G.localSecond :=
  G.second.descent.restrict (ι).toRingHom
    (D.twist.localRestriction true G.fields.F G.fields.E G.first.T).toMonoidHom (ρ.second.comp π.proj)
    (D.twist.localRestriction_apply true G.fields.F G.fields.E G.first.T) fun τ => by
      apply congrArg ρ.second
      exact DFunLike.congr_fun
        (D.twist.comp_deckProj_localRestriction true G.fields.F G.fields.E G.first.T) τ

theorem local_orbits [CharP F p] (hp : ψ.LatticeCompatible p)
    (hw : ¬ p ∣ Nat.card A.datum.weylGroup)
    {b : RegularParameter π ρ.first M.first} {c : RegularParameter π ρ.second M.second}
    (hb : D.Represents x b) {X : ToralPoint A Ω} {Y : ToralPoint B Ω}
    (hx : toralOrbit M.first X = b.val) (hy : toralOrbit M.second Y = c.val)
    (hxy : PairedPoint ψ X Y) : toralOrbit M.first G.first.lift.localVector = b.val ∧
      toralOrbit M.second G.localSecond = c.val := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have hW : IsUnit (Nat.card A.datum.weylGroup : Ω) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff Ω p]
  have h := G.first.lift.localVector_orbit hW hb
  refine ⟨h, Eq.trans ?_ hy⟩
  obtain ⟨a, ha, he⟩ := toralOrbit_eq_iff.mp (h.trans hx.symm)
  obtain ⟨d, hd, had⟩ := leviPartnerRight M a ha
  have hu := G.local_paired.weyl had
  rw [he] at hu
  exact toralOrbit_eq_iff.mpr ⟨d, hd, (PairedPoint.existsUnique p hp X).unique hu hxy⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A} (hd : LeviDirections ρ.first M.first)
    (he : InvariantFrame ρ.first e)

/-- Equations for the first fixed dual torus in the paired interval. -/
def relations₁ : (interval M hd).first.EllipticRelations := by
  letI : Normal G.fields.F G.first.T := G.first.galois.2
  exact G.first.lift.ellipticRelations he _ (by
    change centerRelations A ρ.first ((interval M hd).pair ⊥).first = _
    rw [(interval M hd).base])

/-- Equations for the second fixed dual torus in the paired interval. -/
def relations₂ (hp : ψ.LatticeCompatible p) : (interval M hd).second.EllipticRelations := by
  letI : Normal G.fields.F G.first.T := G.first.galois.2
  have hb : (interval M hd).second.relations ⊥ = centerRelations B ρ.second M.second := by
    change centerRelations B ρ.second ((interval M hd).pair ⊥).second = _
    rw [(interval M hd).base]
  refine ⟨G.second.descent.coinvariants, hb.symm ▸ G.second.descent.coinvariants_le, ?_⟩
  rw [hb]
  obtain ⟨τ, _, hτ⟩ := G.first.lift.elliptic
  exact G.second.descent.finite_coinvariants (D.projection_surjective G.fields.F G.fields.E G.first.T)
    ((invariantFrame_realPush_iff ρ e).mp he) ⟨_, G.second.elliptic hp hτ⟩

end JointLift
end PairedCut
end Langlands.Endoscopy.Weighted
