import Langlands.Endoscopy.CoTempered.RationalComponentRank
import Langlands.Representation.Aubert.General.RationalJacquetRank
import Langlands.Representation.Aubert.Twisted.ConnectedLength

/-! # Canonical rank subrepresentations of the full group -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open Aubert.General.RationalPointFamily Aubert.Twisted Aubert.Twisted.IndexTwo SmoothRep

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    {H : Subgroup G} {E : RationalRealization F H}

section
variable {A B : SmoothRep.{0,u,max (u+1) v} ℂ H} {s t : ℕ}

theorem rank_hom_zero (ha : E.rankProperty.{u,v} s A)
    (hb : E.rankProperty.{u,v} t B) (hne : s ≠ t) (f : A ⟶ B) : f = 0 := by
  have h : (pullbackFunctor E.equiv).map f = 0 := by
    apply hom_eq_zero_of_no_common_irreducibleSubquotient
    intro π hπ h₁ h₂
    obtain ⟨I, hi, hI⟩ := ha π hπ h₁
    obtain ⟨J, hj, hJ⟩ := hb π hπ h₂
    have e := E.chart.series_card_eq.{u,v} (A := π) (B := π) hI hJ
      (fun _ => LinearEquiv.refl ℂ _)
    exact hne (hi.symm.trans (e.trans hj))
  ext x
  exact congrArg (fun k : E.rep A ⟶ E.rep B => hom k x) h

theorem rank_pullback_symm (X : SmoothRep.{0,u,max (u+1) v} ℂ E.chart.X)
    (r : E.chart.rankProperty.{u,v} t X) : E.rankProperty.{u,v} t (pullback E.equiv.symm X) := by
  intro π hπ h
  exact r π hπ (IsSubquotient.of_iso_right h ((pullbackEquivalence E.equiv).counitIso.app X))

/-- A vector belongs to rank `t` if all maps to other ranks kill it. -/
def rankSpace (E : RationalRealization F H) (t : ℕ) (A : SmoothRep.{0,u,max (u+1) v} ℂ H) :
    Submodule ℂ A where
  carrier := {x | ∀ (s : ℕ), t ≠ s → ∀ (B : SmoothRep.{0,u,max (u+1) v} ℂ H),
    E.rankProperty.{u,v} s B → ∀ f : A ⟶ B, hom f x = 0}
  zero_mem' := by intros _ _ _ _ f; exact map_zero (hom f)
  add_mem' := by
    intro x y hx hy s hs B r f
    rw [map_add, hx s hs B r f, hy s hs B r f, add_zero]
  smul_mem' := by
    intro a x hx s hs B r f
    rw [map_smul, hx s hs B r f, smul_zero]

theorem rankSpace_contains (ha : E.rankProperty.{u,v} t A) (f : A ⟶ B) (x : A) :
    hom f x ∈ E.rankSpace.{u,v} t B := by
  intro s hs Y hy g
  change hom (f ≫ g) x = 0
  rw [rank_hom_zero ha hy hs (f ≫ g)]
  rfl

theorem rankSpace_spans (E : RationalRealization F H) (A : SmoothRep.{0,u,max (u+1) v} ℂ H) :
    (⨆ i : Fin (Fintype.card E.chart.Roots + 1), E.rankSpace.{u,v} i.val A) = ⊤ := by
  classical
  let P := rationalAubertDecomposition.{u,v} E.chart.reductive E.chart.i E.chart.ν
    E.chart.maximal E.chart.generic
  let X := E.rep A
  let e := (pullbackEquivalence E.equiv).unitIso.app A
  let T := pullbackFunctor.{u,u,max (u+1) v} E.equiv.symm
  apply top_unique
  intro x _
  have hx : ∑ q, hom (blockIn P q X) (hom (blockProj P q X) (hom e.hom x)) = hom e.hom x := by
    have h := congrArg (fun f : X ⟶ X => hom f (hom e.hom x)) (sum_blockProj_in P X)
    rw [hom_sum_apply] at h
    exact h
  change hom e.inv (hom e.hom x) ∈ _
  erw [← hx]
  apply Submodule.sum_mem
  intro q _
  let i : Fin (Fintype.card E.chart.Roots + 1) :=
    ⟨q.out.card, Nat.lt_succ_of_le (Finset.card_le_univ q.out)⟩
  apply Submodule.mem_iSup_of_mem i
  have r := rationalAubertSupport_rank.{u,v} E.chart.reductive E.chart.i E.chart.ν
    E.chart.maximal E.chart.generic q.out _ (blockObject_mem P q X)
  exact rankSpace_contains (rank_pullback_symm (E := E) (blockObject P q X) r)
    (T.map (blockIn P q X) ≫ e.inv) (hom (blockProj P q X) (hom e.hom x))

theorem rank_of_range_le (f : B ⟶ A) (hf : Function.Injective (hom f))
    (hr : ∀ x, hom f x ∈ E.rankSpace.{u,v} t A) : E.rankProperty.{u,v} t B := by
  classical
  let P := rationalAubertDecomposition.{u,v} E.chart.reductive E.chart.i E.chart.ν
    E.chart.maximal E.chart.generic
  let X := E.rep A
  let e := (pullbackEquivalence E.equiv).unitIso.app A
  let g := (pullbackFunctor E.equiv).map f
  let p := fun q => g ≫ blockProj P q X
  let Q := Quotient (aubertAssociation E.chart.reductive E.chart.i E.chart.ν E.chart.maximal)
  have joint (x : E.rep B) (hx : ∀ q : {q : Q // q.out.card = t}, hom (p q.val) x = 0) :
      x = 0 := by
    apply hf
    refine Eq.trans ?_ (map_zero (hom f)).symm
    refine map_blockProj_jointlyInjective P (𝟭 _) X (hom g x) ?_
    intro q
    by_cases h : q.out.card = t
    · exact hx ⟨q, h⟩
    · have r := rationalAubertSupport_rank.{u,v} E.chart.reductive E.chart.i E.chart.ν
        E.chart.maximal E.chart.generic q.out _ (blockObject_mem P q X)
      exact hr x _ (Ne.symm h) _ (rank_pullback_symm (E := E) (blockObject P q X) r)
        (e.hom ≫ (pullbackFunctor E.equiv.symm).map (blockProj P q X))
  intro π hπ h
  obtain ⟨q, hq⟩ := exists_isSubquotient_of_jointlyInjective
    (fun q : {q : Q // q.out.card = t} => p q.val) joint hπ h
  have r := rationalAubertSupport_rank.{u,v} E.chart.reductive E.chart.i E.chart.ν
    E.chart.maximal E.chart.generic q.val.out _ (blockObject_mem P q.val X)
  obtain ⟨I,hI,k⟩ := r π hπ hq
  exact ⟨I, hI.trans q.property, k⟩
end

variable [LocallyCompactSpace H] [NonarchimedeanGroup H] {D : IndexTwo H}
    {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family)
    (A : SmoothRep.{0,u,max (u+1) v} ℂ G)

/-- The connected rank subspace is stable under the other component. -/
def Matches.rankPart (t : ℕ) : Subrepresentation A.representation := by
  let X := restrictSubgroup H A
  refine D.subrepresentation A.representation (E.rankSpace.{u,v} t X) ?_ ?_
  · intro h x hx s hs Y r f
    change hom f (X.representation h x) = 0
    rw [Representation.IntertwiningMap.isIntertwining, hx s hs Y r f, map_zero]
  · intro x hx s hs Y r f
    let k : X ⟶ pullback C.action.θ X := ofHom {
      toLinearMap := A.representation D.ε
      isIntertwining' h := LinearMap.ext (C.component.{u,u,max (u+1) v} A h) }
    exact hx s hs _ (m.conjugate_rank r) (k ≫ (pullbackFunctor C.action.θ).map f)

theorem Matches.rankPart_rank (t : ℕ) :
    E.rankProperty.{u,v} t (restrictSubgroup H (SmoothRep.subrepresentation A (m.rankPart A t))) :=
  rank_of_range_le ((restrictSubgroupFunctor H).map (SmoothRep.subtype A (m.rankPart A t)))
    (subtype_injective A _) (fun x => x.property)

end Langlands.Endoscopy.CoTempered.RationalRealization
