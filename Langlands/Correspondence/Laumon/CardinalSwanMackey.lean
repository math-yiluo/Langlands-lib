import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CardinalSwanInduction
import Langlands.Correspondence.Laumon.InducedRestrictionSwan

/-!
# Mackey decomposition for cardinality Swan conductors

For chosen representatives of the double cosets, the restricted coinduced
action identifies with the product of its local coinduced actions.
-/

noncomputable section

universe uG uD uH uT uV uK

open CategoryTheory MeasureTheory

namespace Langlands.Henniart.Laumon

section Mackey

variable {G : Type uG} {D : Type uD} {H : Type uH} {T : Type uT}
  [Group G] [Group D] [Group H]
  (i : D →* G) (j : H →* G) (hj : Function.Injective j) (A : Action AddCommGrpCat.{uV} H)

/-- The coinduced action of `D` associated to the double coset of `s`. -/
abbrev mackeyCoinducedAction (s : G) : Action AddCommGrpCat.{max uD uV} D :=
  coinducedAction (restrictInduceSubgroup i j s).subtype
    ((Action.res AddCommGrpCat.{uV} (restrictInduceConj i j hj s)).obj A)

private def mackeyCoinducedProjection (s : G) (b : (coinducedAction j A).V) :
    (mackeyCoinducedAction i j hj A s).V :=
  ⟨fun d ↦ b.1 (s⁻¹ * i d), fun d₀ d ↦ by
    change b.1 (s⁻¹ * i (d₀.1 * d)) =
      (A.ρ (restrictInduceConj i j hj s d₀)).asHom.hom (b.1 (s⁻¹ * i d))
    have h : s⁻¹ * i (d₀.1 * d) = j (restrictInduceConj i j hj s d₀) * (s⁻¹ * i d) := by
      rw [apply_restrictInduceConj, map_mul]
      group
    exact (congrArg b.1 h).trans (b.2 _ _)⟩

variable (s : T → G) (hs : ∀ g : G, ∃! t : T, ∃ d : D, ∃ h : H, g = i d * s t * j h)

include hs in
private lemma existsUnique_coinducedDecomposition (g : G) :
    ∃! t : T, ∃ h : H, ∃ d : D, g = j h * (s t)⁻¹ * i d := by
  obtain ⟨t, ⟨d, h, hdecomp⟩, huniq⟩ := hs g⁻¹
  refine ⟨t, ⟨h⁻¹, d⁻¹, ?_⟩, ?_⟩
  · rw [map_inv, map_inv, ← inv_inv g, hdecomp]
    group
  · rintro t' ⟨h', d', ht'⟩
    apply huniq
    refine ⟨d'⁻¹, h'⁻¹, ?_⟩
    rw [ht', map_inv, map_inv]
    group

private lemma mackeyValue_eq_of_decomposition (r : G)
    (b : (mackeyCoinducedAction i j hj A r).V) {h h' : H} {d d' : D}
    (he : j h * r⁻¹ * i d = j h' * r⁻¹ * i d') :
    (A.ρ h).asHom.hom (b.1 d) = (A.ρ h').asHom.hom (b.1 d') := by
  have he' : r⁻¹ * i (d * d'⁻¹) * r = j (h⁻¹ * h') := by
    rw [map_mul, map_inv, map_mul, map_inv]
    calc
      _ = (j h)⁻¹ * (j h * r⁻¹ * i d) * ((i d')⁻¹ * r) := by group
      _ = _ := by rw [he]; group
  let a : restrictInduceSubgroup i j r := ⟨d * d'⁻¹, by
    rw [mem_restrictInduceSubgroup, he']
    exact ⟨_, rfl⟩⟩
  have ha : restrictInduceConj i j hj r a = h⁻¹ * h' :=
    hj ((apply_restrictInduceConj i j hj r a).trans he')
  have hb : b.1 ((a : D) * d') = (A.ρ (restrictInduceConj i j hj r a)).asHom.hom (b.1 d') :=
    b.2 a d'
  rw [ha, show (a : D) * d' = d by change (d * d'⁻¹) * d' = d; group] at hb
  calc
    _ = (A.ρ h).asHom.hom ((A.ρ (h⁻¹ * h')).asHom.hom (b.1 d')) :=
      congrArg (A.ρ h).asHom.hom hb
    _ = _ := by
      let x : A.V := b.1 d'
      change (A.ρ h).asHom.hom ((A.ρ (h⁻¹ * h')).asHom.hom x) = (A.ρ h').asHom.hom x
      rw [← Action.ρ_mul_apply, mul_inv_cancel_left]

private def mackeyValue (B : ∀ t, (mackeyCoinducedAction i j hj A (s t)).V) (g : G) : A.V :=
  let k := (existsUnique_coinducedDecomposition i j s hs g).exists
  let t := k.choose
  let h := k.choose_spec.choose
  let d := k.choose_spec.choose_spec.choose
  (A.ρ h).asHom.hom ((B t).1 d)

private lemma mackeyValue_eq (B : ∀ t, (mackeyCoinducedAction i j hj A (s t)).V) {g : G}
    (t : T) (h : H) (d : D) (he : g = j h * (s t)⁻¹ * i d) :
    mackeyValue i j hj A s hs B g = (A.ρ h).asHom.hom ((B t).1 d) := by
  let k := (existsUnique_coinducedDecomposition i j s hs g).exists
  have ht : k.choose = t := (existsUnique_coinducedDecomposition i j s hs g).unique
    k.choose_spec ⟨h, d, he⟩
  let a := k.choose_spec.choose
  let b := k.choose_spec.choose_spec.choose
  have hab : g = j a * (s k.choose)⁻¹ * i b := k.choose_spec.choose_spec.choose_spec
  change (A.ρ a).asHom.hom ((B k.choose).1 b) = _
  rw [ht] at hab ⊢
  exact mackeyValue_eq_of_decomposition i j hj A (s t) (B t) (hab.symm.trans he)

/-- The Mackey equivalence sends an equivariant function `b` to the family
`d ↦ b((s t)⁻¹ · i(d))` over the supplied double-coset representatives. -/
def coinducedActionMackeyEquiv :
    (coinducedAction j A).V ≃ ∀ t, (mackeyCoinducedAction i j hj A (s t)).V where
  toFun b t := mackeyCoinducedProjection i j hj A (s t) b
  invFun B := ⟨mackeyValue i j hj A s hs B, fun h g ↦ by
    obtain ⟨t, a, d, he⟩ := (existsUnique_coinducedDecomposition i j s hs g).exists
    have he' : j h * g = j (h * a) * (s t)⁻¹ * i d := by rw [he, map_mul]; group
    rw [mackeyValue_eq i j hj A s hs B t (h * a) d he',
      mackeyValue_eq i j hj A s hs B t a d he]
    exact Action.ρ_mul_apply A h a ((B t).1 d)⟩
  left_inv b := by
    apply Subtype.ext
    funext g
    obtain ⟨t, a, d, he⟩ := (existsUnique_coinducedDecomposition i j s hs g).exists
    change mackeyValue i j hj A s hs (fun t ↦ mackeyCoinducedProjection i j hj A (s t) b) g = b.1 g
    rw [mackeyValue_eq i j hj A s hs _ t a d he]
    have e : g = j a * ((s t)⁻¹ * i d) := he.trans (mul_assoc _ _ _)
    exact (b.2 a _).symm.trans (congrArg b.1 e.symm)
  right_inv B := by
    funext t
    apply Subtype.ext
    funext d
    change mackeyValue i j hj A s hs B ((s t)⁻¹ * i d) = (B t).1 d
    have e : (s t)⁻¹ * i d = j 1 * (s t)⁻¹ * i d := by simp
    rw [mackeyValue_eq i j hj A s hs B t 1 d e, map_one, End.one_asHom]
    rfl

/-- The Mackey equivalence is equivariant for right translation by `D`. -/
theorem coinducedActionMackeyEquiv_ρ (b : (coinducedAction j A).V) (d : D) (t : T) :
    coinducedActionMackeyEquiv i j hj A s hs (((coinducedAction j A).ρ (i d)).asHom.hom b) t =
      ((mackeyCoinducedAction i j hj A (s t)).ρ d).asHom.hom
        (coinducedActionMackeyEquiv i j hj A s hs b t) := by
  apply Subtype.ext
  funext x
  change b.1 (((s t)⁻¹ * i x) * i d) = b.1 ((s t)⁻¹ * i (x * d))
  rw [map_mul, mul_assoc]

/-- The `P`-fixed elements on the two sides of the Mackey equivalence correspond. -/
def coinducedActionMackeyFixedEquiv (P : Subgroup D) :
    actionFixedElements ((Action.res _ i).obj (coinducedAction j A)) P ≃
      ∀ t, actionFixedElements (mackeyCoinducedAction i j hj A (s t)) P := by
  let e := coinducedActionMackeyEquiv i j hj A s hs
  refine (e.subtypeEquiv (fun b ↦ ?_)).trans Equiv.subtypePiEquivPi
  change (∀ d ∈ P, ((coinducedAction j A).ρ (i d)).asHom.hom b = b) ↔ _
  constructor
  · intro hb t d hd
    rw [← coinducedActionMackeyEquiv_ρ i j hj A s hs, hb d hd]
  · intro hb d hd
    apply e.injective
    funext t
    exact (coinducedActionMackeyEquiv_ρ i j hj A s hs b d t).trans (hb t d hd)

end Mackey

section Swan

open Langlands.Ramification.Local

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Ω : Type uD} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- The cardinality Swan integrand of a finite discrete Galois action is integrable. -/
theorem integrable_absoluteCardinalSwanIntegrand
    (A : Action AddCommGrpCat.{uV} (Ω ≃ₐ[K] Ω)) [Finite A.V]
    (hA : Action.IsDiscreteModule A) :
    IntegrableOn (absoluteCardinalSwanIntegrand K Ω A) (Set.Ioi 0) := by
  obtain ⟨L, hL⟩ :=
    exists_fixingSubgroup_forall_ρ_eq A hA (MonoidHom.id _) continuous_id
  obtain ⟨n, hn⟩ := exists_lowerRamificationGroup_eq_bot (localTopologicalData K L) K
  have hker : ∀ g ∈ (absoluteFiniteRestriction K Ω L).toMonoidHom.ker, ∀ a : A.V,
      (A.ρ g).asHom.hom a = a := by
    intro g hg
    change g ∈ (AlgEquiv.restrictNormalHom L.toIntermediateField).ker at hg
    rw [IntermediateField.restrictNormalHom_ker] at hg
    exact hL g hg
  exact (absoluteCardinalSwan_eq_sum A L hker (Nat.succ_pos n) (hn (n + 1) n.le_succ)).1

variable {G : Type uG} {H : Type uH} {T : Type uT} [Group G] [Group H]
  (i : (Ω ≃ₐ[K] Ω) →* G) (j : H →* G) (hj : Function.Injective j) [j.range.FiniteIndex]
  (A : Action AddCommGrpCat.{uV} H) [Finite A.V]
  [Fintype T] (s : T → G)
  (hs : ∀ g : G, ∃! t : T, ∃ d : (Ω ≃ₐ[K] Ω), ∃ h : H, g = i d * s t * j h)

include hs in
/-- The Swan conductor of the restriction of a finite coinduced module is the sum
over the double cosets of the conductors of the corresponding local coinductions. -/
theorem absoluteCardinalSwan_mackey
    (hint : ∀ t, IntegrableOn (absoluteCardinalSwanIntegrand K Ω
      (mackeyCoinducedAction i j hj A (s t))) (Set.Ioi 0)) :
    absoluteCardinalSwan K Ω ((Action.res _ i).obj (coinducedAction j A)) =
      ∑ t, absoluteCardinalSwan K Ω (mackeyCoinducedAction i j hj A (s t)) := by
  let B (t : T) := mackeyCoinducedAction i j hj A (s t)
  let P (v : ℝ) := localAbsoluteUpperRamificationGroup K Ω v
  have hB (t : T) : Finite (B t).V := by
    have : ((restrictInduceSubgroup i j (s t)).subtype).range.FiniteIndex := by
      rw [Subgroup.range_subtype]
      infer_instance
    have : Finite ((Action.res _ (restrictInduceConj i j hj (s t))).obj A).V := ‹Finite A.V›
    exact coinducedActionFiniteOfFiniteIndex _ _
  have hpoint (v : ℝ) :
      absoluteCardinalSwanIntegrand K Ω ((Action.res _ i).obj (coinducedAction j A)) v =
        ∑ t, absoluteCardinalSwanIntegrand K Ω (B t) v := by
    change Real.log ((Nat.card (coinducedAction j A).V : ℝ) /
      Nat.card (actionFixedElements ((Action.res _ i).obj (coinducedAction j A)) (P v))) =
        ∑ t, Real.log ((Nat.card (B t).V : ℝ) / Nat.card (actionFixedElements (B t) (P v)))
    rw [Nat.card_congr (coinducedActionMackeyEquiv i j hj A s hs), Nat.card_pi,
      Nat.card_congr (coinducedActionMackeyFixedEquiv i j hj A s hs (P v)), Nat.card_pi]
    push_cast
    rw [← Finset.prod_div_distrib, Real.log_prod]
    intro t _
    have : Finite (B t).V := hB t
    have : Nonempty (actionFixedElements (B t) (P v)) :=
      ⟨⟨0, fun _ _ ↦ map_zero _⟩⟩
    apply div_ne_zero
    · exact_mod_cast (Nat.card_pos (α := (B t).V)).ne'
    · exact_mod_cast (Nat.card_pos (α := actionFixedElements (B t) (P v))).ne'
  unfold absoluteCardinalSwan
  rw [setIntegral_congr_fun measurableSet_Ioi (fun v _ ↦ hpoint v)]
  simpa only [Finset.sum_apply] using
    integral_finsetSum Finset.univ (fun t _ ↦ hint t)

end Swan

end Langlands.Henniart.Laumon
