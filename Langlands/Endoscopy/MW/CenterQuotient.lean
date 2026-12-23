import Langlands.Endoscopy.MW.CenterEvaluation
import Langlands.Endoscopy.MW.TorusIndex
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! # The central quotient of a twisted standard Levi -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Nonstandard Multiplicative

/-- The natural comparison modulo a subgroup, with `f` the difference map. -/
def centralMap {A : Type*} [CommGroup A] (f : A →* A) (Z : Subgroup A) :
    (f.ker ⧸ Z.subgroupOf f.ker) →* (A ⧸ (Z ⊔ f.range)) :=
  QuotientGroup.map _ _ f.ker.subtype fun _ h => Subgroup.mem_sup_left h

variable {H : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] (M : StandardLevi H Γ)

/-- The pinned twist preserves the Levi and commutes with the based action. -/
structure LeviTwist where
  θ : basedAutomorphisms H.datum H.base
  finite : IsOfFinOrder θ
  stable : ∀ i, i ∈ M.J ↔ θ.val.indexEquiv i ∈ M.J
  commute : ∀ γ, Commute θ (M.ρ γ)

namespace LeviTwist
variable {M} (t : LeviTwist M)

def omitted : Equiv.Perm ↥(H.simple \ M.J) :=
  t.θ.val.indexEquiv.subtypeEquiv fun i =>
    and_congr (t.θ.property i) (not_congr (t.stable i))

/-- Action of the twist on the Galois orbits of omitted simple roots. -/
def perm : Equiv.Perm M.Orbits := by
  refine Quotient.congr t.omitted ?_
  intro i j
  have he (γ : Γ) : (M.ρ γ).val.indexEquiv (t.omitted i).val =
      t.θ.val.indexEquiv ((M.ρ γ).val.indexEquiv i) :=
    congrArg (fun a : basedAutomorphisms H.datum H.base => a.val.indexEquiv i)
      (t.commute γ).eq.symm
  constructor
  · rintro ⟨γ, h⟩
    exact ⟨γ, (he γ).trans (congrArg t.θ.val.indexEquiv h)⟩
  · rintro ⟨γ, h⟩
    exact ⟨γ, t.θ.val.indexEquiv.injective ((he γ).symm.trans h)⟩

/-- The action on the fixed Levi center. -/
def action : M.fixed →* M.fixed where
  toFun z := ⟨dualAction H t.θ.val z.val, by
    constructor
    · intro i hi
      have hs : t.θ.val.indexEquiv.symm i ∈ M.J := by
        rw [t.stable, Equiv.apply_symm_apply]
        exact hi
      simp only [dualAction_apply, RootPairing.Equiv.coweightEquiv_apply,
        RootPairing.Hom.coroot_coweightMap_apply]
      exact z.property.1 _ hs
    · intro γ
      have h := (t.commute γ).map ((dualAction H).comp
        (basedAutomorphisms H.datum H.base).subtype)
      exact (DFunLike.congr_fun h.eq.symm z.val).trans
        (congrArg (dualAction H t.θ.val) (z.property.2 γ))⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)

def difference : M.fixed →* M.fixed := MonoidHom.id _ / t.action

/-- The quotient map of MW I.3.3 (2). -/
def comparison := centralMap t.difference
  ((LocalDuality.pinnedFixedCentre H M.ρ).comap M.fixed.subtype)

/-- The difference operator on the character lattice of the adjoint center
in orbit coordinates. -/
def delta : Module.End ℤ (M.Orbits →₀ ℤ) :=
  LinearMap.id - (Finsupp.domLCongr t.perm.symm).toLinearMap

end LeviTwist

/-- Surjectivity and order of the kernel in omitted-root coordinates. -/
def CenterQuotientStatement : Prop :=
  ∀ (H : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] [Finite Γ]
    (M : StandardLevi H Γ) (t : LeviTwist M),
    (∀ z o, M.eval (t.action z) o = M.eval z (t.perm.symm o)) ∧
    (∀ b : M.Orbits → ℂˣ, (∀ o, b (t.perm o) = b o) →
      ∃ z ∈ t.difference.ker, M.eval z = b) ∧
    Function.Surjective t.comparison ∧ Finite t.comparison.ker ∧
    (Nat.card t.comparison.ker : ℝ) =
      |LinearMap.det ((TorusIndex.moving t.delta).baseChange ℝ)|

end Langlands.Endoscopy.MW
