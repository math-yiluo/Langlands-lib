import Langlands.Endoscopy.Weighted.FacetQuotientAction
import Langlands.Endoscopy.Weighted.GradedNilpotentRaisingProof

/-! # Finite sums of translates in a nearby facet -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie Classical

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

private theorem coset_indicator {V : Type*} [AddCommGroup V] (A : Set V) [Fintype A]
    (y z : V) :
    ((fun a => y + a) '' A).indicator (fun _ => (1 : ℂ)) z =
      ∑ a : A, ({y + a.val} : Set V).indicator (fun _ => (1 : ℂ)) z := by
  by_cases hz : z ∈ (fun a => y + a) '' A
  · rw [Set.indicator_of_mem hz]
    obtain ⟨a, ha, rfl⟩ := hz
    rw [Fintype.sum_eq_single (⟨a, ha⟩ : A)]
    · simp
    · intro b hb
      apply Set.indicator_of_notMem
      intro h
      exact hb (Subtype.ext (add_left_cancel (Set.mem_singleton_iff.mp h)).symm)
  · rw [Set.indicator_of_notMem hz]
    symm
    exact Finset.sum_eq_zero fun a _ => Set.indicator_of_notMem
      (fun h => hz ⟨a, a.property, (Set.mem_singleton_iff.mp h).symm⟩) _

private theorem sum_coset {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [MulAction G V]
    (A : Set V) [Finite A] (x y : V) (horb : ∀ a ∈ A, ∃ g : G, g • x = y + a) (z : V) :
    (∑ g : G, ((fun a => y + a) '' A).indicator (fun _ => (1 : ℂ)) (g • z)) =
      Nat.card A • ∑ g : G, ({x} : Set V).indicator (fun _ => (1 : ℂ)) (g • z) := by
  let := Fintype.ofFinite A
  simp only [coset_indicator]
  rw [Finset.sum_comm, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨b, hb⟩ := horb a a.property
  rw [← hb]
  refine Fintype.sum_equiv (Equiv.mulLeft b⁻¹) _ _ fun g => ?_
  rw [show Equiv.mulLeft b⁻¹ g = b⁻¹ * g from rfl, mul_smul]
  simp only [Set.indicator, Set.mem_singleton_iff, inv_smul_eq_iff]

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {v : ToralPoint D ℚ} {d : ℚ}
  {M : Residual t v} {f : C.Coordinates}

namespace Compact

variable (U : Compact f M)

/-- Sum the translates by one compact lift of each residual element. -/
def sumTranslates (φ : RationalLie.Space C.G → ℂ) : RationalLie.Space C.G → ℂ :=
  letI := Fintype.ofFinite M.H
  fun X => ∑ g : M.H, φ ((U.onto g).choose.val • X)

theorem sumTranslates_inflate (hc : C.Realizes t) (hv : t.Position v) (φ : t.grade v d → ℂ) :
    U.sumTranslates (hc.inflate f hv φ) =
      hc.inflate f hv (fun z =>
        letI := Fintype.ofFinite M.H
        ∑ g : M.H, φ (g • z)) := by
  funext X
  have hl (g : M.H) : U.red (U.onto g).choose = g := (U.onto g).choose_spec
  simp only [sumTranslates, U.inflate_smul hc hv, hl]
  by_cases h : X ∈ f.lattice v d <;> simp [Chart.Realizes.inflate, h]

theorem sumTranslates_coset (hc : C.Realizes t) (hv : t.Position v)
    (S : Set (t.grade v d)) [Finite S] (X Y : t.grade v d)
    (horb : ∀ a ∈ S, ∃ g : M.H, g • X = Y + a) :
    U.sumTranslates (hc.inflate f hv (((fun a => Y + a) '' S).indicator (fun _ => 1))) =
      Nat.card S • U.sumTranslates (hc.inflate f hv (({X} : Set _).indicator (fun _ => 1))) := by
  rw [U.sumTranslates_inflate, U.sumTranslates_inflate]
  funext z
  by_cases hz : z ∈ f.lattice v d
  · simp only [Pi.smul_apply, Chart.Realizes.inflate, dite_eq_left hz]
    let := Fintype.ofFinite M.H
    exact sum_coset S X Y horb _
  · simp [Chart.Realizes.inflate, hz]

end Compact

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {E : Chart R Q} {g : E.Coordinates} {w : Words W} {e N : ℕ}

/-- Sum both tests using the same residual elements in the two compact groups. -/
def CommonModel.sumTranslates (U : CommonModel f g t v)
    (φ : (RationalLie.Space C.G → ℂ) × (RationalLie.Space E.G → ℂ)) :
    (RationalLie.Space C.G → ℂ) × (RationalLie.Space E.G → ℂ) :=
  (U.left.sumTranslates φ.1, U.right.sumTranslates φ.2)

/-- The nearby singleton and the original nilpotent singleton have proportional
sums of translates by lifts in the original compact groups. -/
theorem TameCommonFacets.nearby_sum (Z : TameCommonFacets C E w t e) (h : t.Admissible v d)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hc : C.MaxApartment) {X : t.grade v d} (hx : (Z.grading h).Nilpotent d X) :
    ∃ (a : (Z.atAdmissible h).M.H) (m : D.X →ₗ[ℤ] ℤ),
      t.Direction m ∧ t.weightTwo v d m (a • X) ∧ 0 < Nat.card (t.higher v d m) ∧
      ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ δ < ε ∧ ¬ ringChar k ∣ δ.den ∧
        ∃ h' : t.Admissible (step v m δ) (d + 2 * δ),
          CellClosure (cuts R) e (step v m δ, d + 2 * δ) (v, d) ∧
          (Z.atAdmissible h).sumTranslates (Z.tests (step v m δ) (d + 2 * δ) h'.1
            (({t.project (step v m δ) (d + 2 * δ) v d h'.1 h.1 (a • X)} : Set _).indicator
              (fun _ => 1))) =
          Nat.card (t.higher v d m) • (Z.atAdmissible h).sumTranslates
            (Z.tests v d h.1 (({X} : Set _).indicator (fun _ => 1))) := by
  obtain ⟨a, _, _, m, _, _, hm, hX, horb, hstep⟩ :=
    Z.nearby_nilpotent h GradedNilpotent.gradedNilpotentRaising hp hr hc hx
  let := Z.finite v d h.1
  have : Nonempty (t.higher v d m) := ⟨⟨0, t.zero_mem_higher v d m⟩⟩
  refine ⟨a, m, hm, hX, Nat.card_pos, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hl, hd, h', hcl, he⟩ := hstep ε hε
  refine ⟨δ, hδ, hl, hd, h', hcl, ?_⟩
  rw [← he]
  exact Prod.ext
    ((Z.atAdmissible h).left.sumTranslates_coset Z.real h.1 _ X (a • X) horb)
    ((Z.atAdmissible h).right.sumTranslates_coset Z.real' h.1 _ X (a • X) horb)

end Langlands.Endoscopy.Weighted.Facet
