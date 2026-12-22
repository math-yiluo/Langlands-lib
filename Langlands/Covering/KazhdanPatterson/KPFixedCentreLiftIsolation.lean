import Langlands.Covering.KazhdanPatterson.KPFixedCentreStarGlobal
import Langlands.Covering.KazhdanPatterson.KPFixedCentreExceptionalAlternative

/-! # Testing fixed-centre uniqueness on one discrete decomposition -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Global NumberField IsDedekindDomain Automorphic KTheory
open Langlands.Analysis Filter
open GlobalClassFieldTheory.Reciprocity
open scoped _root_.InnerProductSpace Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {n r : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c)
local notation "P" => Global.FinitePlace K
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
  (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K r) (a b w : Global.FinitePlace K)
local notation "A" => Submodule ℂ (Lp ℂ 2 δ)
local notation "Ell" => fun v : P => IsKPFinitePlaceEllipticComponent hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property δ hδ
local notation "L" => fun v : P => IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e δ hδ S

/-- Among members of the given family, a full lift excludes every other
weak lift with elliptic components at `a,b`. -/
def HasLiftIsolation (𝓑 : Set A) : Prop :=
  ∀ X ∈ 𝓑, C.HasExactExceptions hδ Ω e S ∅ X →
    ∀ Y ∈ 𝓑, C.IsWeakFixedCentreLift e S hδ Ω Y → (Ell) a Y → (Ell) b Y → Y = X

/-- Isolation in a complete orthogonal decomposition implies uniqueness
among all discrete subspaces, provided there is a full member. -/
theorem HasLiftIsolation.uniqueFiniteLift (𝓑 : Set A)
    (hB : ∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X)
    (ho : 𝓑.Pairwise (fun X Y => X ⟂ Y)) (hd : (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ))
    (hi : C.HasLiftIsolation hδ Ω e S a b 𝓑) {X : A} (hx : X ∈ 𝓑) (hl : C.HasExactExceptions hδ Ω e S ∅ X) :
    C.HasUniqueFiniteLift hδ e S Ω a b := by
  refine ⟨X,hl.1,hl.2.1,fun v => hl.2.2.1 ⟨v, Finset.notMem_empty v⟩,?_⟩
  intro Y hy hyz hyc hya hyb
  have hperp (W : A) (hw : W ∈ 𝓑) (hne : W ≠ X) : Y ⟂ W := by
    by_contra hn
    have hnorm : ∀ g (x : Lp ℂ 2 δ), ‖kpL2RightAction δ hδ g x‖ = ‖x‖ :=
      fun g x => (kpL2RightTranslate δ hδ g).norm_map x
    obtain ⟨u, hu⟩ := exists_linearIsometryEquiv_of_inner_ne_zero
      (kpL2RightAction δ hδ) hnorm hy.2 (hB W hw)
      (1 : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ) 1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (by
        by_contra! h
        apply hn
        exact fun y hy' => (Submodule.mem_orthogonal' W y).mpr fun x hx' => h y hy' x hx')
    have hu' : IsKPL2UnitarilyEquivalent δ hδ W Y := ⟨u,hu⟩
    have hg : IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val W := by
      refine ⟨?_,hB W hw⟩
      intro x hx' z
      obtain ⟨y, he⟩ := u.surjective ⟨x,hx'⟩
      have ht := hu (NormalizedTwoCocycle.Extension.inl C.datum.cocycle z) y ((C.ε.val z : ℂ) • y)
        (hy.1 y.property z).symm
      rw [map_smul,he] at ht
      exact ht.symm
    have he (v : P) (hv : (Ell) v Y) : (Ell) v W := by
      obtain ⟨U,V,_,_,_,_,ρ,τ,his,hm,hs⟩ := hv
      exact ⟨U,V,_,_,_,_,ρ,τ,hu'.isotypic hy.2.1 his,hm,hs⟩
    refine hne (hi X hx hl W hw ⟨hg,hu'.centralAction hyz,?_⟩ (he a hya) (he b hyb))
    filter_upwards [hyc] with v hv
    obtain ⟨U,V,_,_,_,_,ρ,τ,his,hm,hs⟩ := hv
    exact ⟨U,V,_,_,_,_,ρ,τ,hu'.isotypic hy.2.1 his,hm,hs⟩
  have hle : Y ≤ X := by
    let : CompleteSpace X := hl.1.2.1.completeSpace_coe
    intro y hy'
    have hp := X.starProjection_apply_mem y
    have horth : y - X.starProjection y ∈ (sSup 𝓑).topologicalClosureᗮ := by
      rw [Submodule.orthogonal_closure, sSup_eq_iSup', ← Submodule.iInf_orthogonal]
      refine (Submodule.mem_iInf _).mpr fun j => ?_
      by_cases he : j.val = X
      · rw [he]
        exact X.sub_starProjection_mem_orthogonal y
      exact j.valᗮ.sub_mem ((hperp _ j.property he).le hy') ((ho hx j.property (Ne.symm he)).le hp)
    have hspan : Y ≤ (sSup 𝓑).topologicalClosure := by
      rw [hd]
      exact (le_sSup (s := {V | IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) V}) hy.2).trans
        (Submodule.le_topologicalClosure _)
    have hin : y - X.starProjection y ∈ (sSup 𝓑).topologicalClosure ⊓ (sSup 𝓑).topologicalClosureᗮ :=
      ⟨Submodule.sub_mem _ (hspan hy') (Submodule.le_topologicalClosure _ (le_sSup hx hp)),horth⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hin
    rw [hin]
    exact hp
  exact (hl.1.2.2.2.2 Y hle hy.2.1 hy.2.2.2.1).resolve_left hy.2.2.1

/-- The asserted uniqueness forces isolation in every family and excludes
already the first of the two configurations. Its member missing only `w`
would be a competitor elliptic at both `a` and `b`. -/
theorem HasUniqueFiniteLift.isolation (haw : w ≠ a) (hbw : b ≠ w)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) S) (hb : HasKPAuxiliaryDiscreteSeries b (e b) S)
    (hu : C.HasUniqueFiniteLift hδ e S Ω a b) (𝓑 : Set A) :
    C.HasLiftIsolation hδ Ω e S a b 𝓑 ∧ ¬ C.HasThreeExceptionalMembers hδ Ω e S b w 𝓑 := by
  obtain ⟨J,_,_,hl,hj⟩ := hu
  constructor
  · intro X _ hx Y _ hy hya hyb
    have h (v : P) : (L) v X := hx.2.2.1 ⟨v,Finset.notMem_empty v⟩
    exact (hj Y hy.1 hy.2.1 hy.2.2 hya hyb).trans (hj X hx.1 hx.2.1 (Eventually.of_forall h)
      (C.elliptic_of_auxiliary_lift a hδ e S ha (h a)) (C.elliptic_of_auxiliary_lift b hδ e S hb (h b))).symm
  rintro ⟨_,_,Y,_,_,hy,_⟩
  have he := hj Y hy.1 hy.2.1 (LiftsOutside.eventually C e S hδ hy.2.2.1)
    (C.elliptic_of_auxiliary_lift a hδ e S ha (hy.2.2.1 ⟨a,by simpa using haw.symm⟩))
    (C.elliptic_of_auxiliary_lift b hδ e S hb (hy.2.2.1 ⟨b,by simpa using hbw⟩))
  exact (hy.2.2.2 w (Finset.mem_singleton_self _)).1 (he.symm ▸ hl w)

/-- Under the switching comparison hypotheses, existence and uniqueness
are equivalent to two exclusions in any one complete orthogonal family. -/
theorem uniqueFiniteLift_iff_isolation (hr : 0 < r)
    (hsplit : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hpw : C.HasMatchedSourcePowers ⟨S,hsplit⟩)
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} (hχ : S.HasCentralCharacter χ)
    (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion x)
    (hmet : ∀ v, IsKPIrreducibleMeticLocalComponent n S v (e v))
    (hl : KPIrreducibleMeticLocalComponentLiftStatement)
    (hsc : HasKPSupercuspidalSource a (e a) S)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) S) (hb : HasKPAuxiliaryDiscreteSeries b (e b) S)
    (hw : HasKPAuxiliaryDiscreteSeries w (e w) S) (hm : C.HasSwitchingTransfer ⟨S,hsplit⟩ a b w)
    (hn : δ ≠ 0) (hf : IsFiniteMeasure δ) (𝓑 : Set A)
    (hB : ∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X)
    (ho : 𝓑.Pairwise (fun X Y => X ⟂ Y)) (hd : (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ)) :
    C.HasUniqueFiniteLift hδ e S Ω a b ↔ C.HasLiftIsolation hδ Ω e S a b 𝓑 ∧
      ¬ (C.HasThreeExceptionalMembers hδ Ω e S b w 𝓑 ∧ C.HasThreeExceptionalMembers hδ Ω e S w b 𝓑) := by
  constructor
  · intro hu
    obtain ⟨hi,hex⟩ := hu.isolation C hδ Ω e S a b w haw hbw ha hb 𝓑
    exact ⟨hi, fun hm => hex hm.1⟩
  rintro ⟨hi,hex⟩
  have halt := C.alternative_of_switchingTransfer hr ⟨S,hsplit⟩ hpw hχ hΩ a b w hab haw hbw
    e he heK hmet hl hsc hb hw hm hδ hn hf 𝓑 hB ho hd
  obtain ⟨X,hx,hlx⟩ := halt.resolve_right hex
  exact hi.uniqueFiniteLift C hδ Ω e S a b 𝓑 hB ho hd hx hlx

end Langlands.KazhdanPatterson.KPTraceCoverData
