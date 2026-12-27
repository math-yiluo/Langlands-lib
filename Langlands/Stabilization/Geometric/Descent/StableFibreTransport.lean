import Langlands.Stabilization.Geometric.Descent.StableSum
import Langlands.Stabilization.Geometric.Descent.SemisimpleLift

/-! # Stable fibres and representatives over a common central quotient -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type} [Field F] [NumberField F] {Q : GlobalKGroup F} {S : Finset (Place F)}

/-- The local tuple together with its global component index. -/
abbrev StableTuple (Q : GlobalKGroup F) (S : Finset (Place F)) :=
  Σ i : Q.Index, Q.ComponentPoints S (Q.indices S i)

namespace StableTuple

variable {x y : StableTuple Q S}

/-- Reindex by equality of the local tuple in the common quotient. -/
def identify (e : x = y) : StableFibre Q S x.1 x.2 ≃ StableFibre Q S y.1 y.2 :=
  Equiv.cast (congrArg (fun z : StableTuple Q S => StableFibre Q S z.1 z.2) e)

theorem representative (e : x = y) (d : StableFibre Q S x.1 x.2)
    (s : (Q.component y.1).points) (hs : StableLiftAt Q S y.1 y.2 s)
    (hd : (identify e d).val = {t | StableConjugate (Q.component y.1).reductive s t}) :
    ∃ a, StableLiftAt Q S x.1 x.2 a ∧
      d.val = {t | StableConjugate (Q.component x.1).reductive a t} ∧
      (⟨x.1, a⟩ : Σ i, (Q.component i).points) = ⟨y.1, s⟩ := by
  subst y
  exact ⟨s, hs, hd, rfl⟩

end StableTuple

variable {G G' : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {q' : GlobalCentralExtension G' Q} {χ : q.globalKernel.Character}
    {χ' : q'.globalKernel.Character} {T : GeometricTests χ S} {T' : GeometricTests χ' S}
    {A : DistributionBasis χ S T} {A' : DistributionBasis χ' S T'} {e : A.ΔE} {e' : A'.ΔE}
    {B : StableBase A e} {B' : StableBase A' e'}

namespace StableBase

def tuple (B : StableBase A e) : StableTuple Q S := ⟨q.index B.i, B.x⟩

def Representative.sectionAt {d : B.Fibre} (p : B.Representative d) :
    Σ i, (Q.component i).points := ⟨q.index B.i, p.image⟩

variable (h : B'.tuple = B.tuple) (d : B'.Fibre)
    (p : B.Representative (StableTuple.identify h d))

/-- Lift the very same quotient section. There is no need to compare
boundedness of distinct representatives in one stable class. -/
theorem exists_same_section : ∃ p' : B'.Representative d, p'.sectionAt = p.sectionAt := by
  obtain ⟨a, ha, hd, he⟩ := StableTuple.representative h d p.image p.matchesAt p.represents
  obtain ⟨s, hs⟩ := (q'.toCentralExtension.componentQuotient B'.i).surjective a
  subst a
  exact ⟨⟨s, (q'.toCentralExtension.semisimple_map_iff B'.i s).mp ha.1, ha, hd⟩, he⟩

/-- A representative over the upper group with the prescribed quotient image. -/
def liftRepresentative : B'.Representative d := (exists_same_section h d p).choose

theorem liftRepresentative_section : (liftRepresentative h d p).sectionAt = p.sectionAt :=
  (exists_same_section h d p).choose_spec

theorem liftRepresentative_indicator : (liftRepresentative h d p).indicator = p.indicator := by
  let w := fun z : Σ i, (Q.component i).points =>
    stableIndicator (Q.component z.1).reductive S z.2
  change w (liftRepresentative h d p).sectionAt = w p.sectionAt
  rw [liftRepresentative_section]

end StableBase

namespace StableSum

variable {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {C : CoefficientFamilies.{0,0,0,0} A} {C' : CoefficientFamilies.{0,0,0,0} A'}
    (Y : StableSum W C B) (Y' : StableSum W C' B')

/-- Transfer both finiteness and the identity even when the common fibre is empty. -/
theorem formula_iff (h : B'.tuple = B.tuple)
    (ha : C.bEll ⟨B.i, B.ambient⟩ e = C'.bEll ⟨B'.i, B'.ambient⟩ e')
    (hs : ∀ d : B'.Fibre, Y'.summand d = Y.summand (StableTuple.identify h d)) :
    Y.Formula ↔ Y'.Formula := by
  let σ : B'.Fibre ≃ B.Fibre := StableTuple.identify h
  have hv : Y'.value = Y.value := finsum_eq_of_bijective σ σ.bijective hs
  have hf : Function.support Y'.summand = σ ⁻¹' Function.support Y.summand := by
    ext d
    exact not_congr (iff_of_eq (congrArg (· = 0) (hs d)))
  rw [Formula, Formula, hv, ha, hf]
  refine and_congr_left' ⟨fun ht => ht.preimage σ.injective.injOn, fun ht => ?_⟩
  apply (ht.image σ).subset
  intro z hz
  obtain ⟨d, rfl⟩ := σ.surjective z
  exact ⟨d, hz, rfl⟩

end StableSum
end Langlands.Stabilization.Geometric.Descent
