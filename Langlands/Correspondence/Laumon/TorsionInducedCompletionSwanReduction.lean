import Langlands.Correspondence.Laumon.CoverCompletionUpperRamification
import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CardinalSwanMackey
import Langlands.Correspondence.Laumon.CoverCompletionInvariants
import Langlands.Correspondence.Laumon.CoverPlaceDoubleCoset
import Langlands.Correspondence.Laumon.GaloisTransportTopology
import Mathlib.Topology.Algebra.ClopenNhdofOne

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry MeasureTheory IsLocalRing
open Langlands.Ramification.Local Langlands.ClassFieldTheory.Local
open scoped Langlands.ClassFieldTheory.Local

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section Coinduction

variable {D H J : Type*} [Group D] [Group H] [Group J]
  (e : J ≃* H) (i : H →* D) (A : Action AddCommGrpCat.{v} H)

/-- Changing the inducing group along an isomorphism leaves the coinduced action unchanged. -/
private def coinducedActionCongrDomain :
    coinducedAction (i.comp e.toMonoidHom) ((Action.res _ e.toMonoidHom).obj A) ≅
      coinducedAction i A := by
  let a : coinducedSubgroup (i.comp e.toMonoidHom) ((Action.res _ e.toMonoidHom).obj A) ≃+
      coinducedSubgroup i A :=
    { toFun f := ⟨f.1, fun h g ↦ by
        have hf := f.2 (e.symm h) g
        change f.1 (i (e (e.symm h)) * g) = (A.ρ (e (e.symm h))).asHom.hom (f.1 g) at hf
        rw [e.apply_symm_apply] at hf
        exact hf⟩
      invFun f := ⟨f.1, fun j g ↦ f.2 (e j) g⟩
      left_inv _ := Subtype.ext rfl
      right_inv _ := Subtype.ext rfl
      map_add' _ _ := Subtype.ext rfl }
  exact Action.mkIso a.toAddCommGrpIso (fun _ ↦ AddCommGrpCat.ext fun _ ↦ Subtype.ext rfl)

end Coinduction

section Cover

variable {F KX KY ΩF ΩX ΩY : Type*} [Field F] [Field KX] [Field KY] [Field ΩF] [Field ΩX]
  [Field ΩY] [Algebra F ΩF] [Algebra KX ΩX] [Algebra KY ΩY] [Algebra KX KY]
  (ι : ΩX →+* ΩF) (φ : Gal(ΩF/F) →* Gal(ΩX/KX))
  (hφ : ∀ σ a, ι (φ σ a) = σ (ι a))
  (τ : ΩY ≃+* ΩX) (hτ : ∀ a : KX,
    τ (algebraMap KY ΩY (algebraMap KX KY a)) = algebraMap KX ΩX a)
  (s : Gal(ΩX/KX))

local notation "E" => coverCompletionField F KY ι τ s
local notation "j" => galoisTransportHom τ hτ
local notation "c" => coverCompletionHom (KY := KY) ι φ hφ τ s
local notation "r" => (AlgEquiv.restrictScalarsHom F : Gal(ΩF/E) →* Gal(ΩF/F))

/-- The two conjugations in the completion map cancel after transport to `ΩX`. -/
private lemma galoisTransportHom_coverCompletionHom (σ : Gal(ΩF/E)) :
    j (c σ) = s⁻¹ * φ (r σ) * s := by
  ext x
  rw [galoisTransportHom_apply, coverCompletionHom_apply, τ.apply_symm_apply, τ.apply_symm_apply]
  rfl

include hφ in
/-- The stabilizer of the double coset is the fixing subgroup of the corresponding local field. -/
private lemma restrictInduceSubgroup_eq_coverCompletionField_fixingSubgroup :
    restrictInduceSubgroup φ j s = (E).fixingSubgroup := by
  ext σ
  rw [mem_restrictInduceSubgroup, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro ⟨h, hh⟩ x hx
    change x ∈ IntermediateField.adjoin F (Set.range fun b : KY ↦
      ι (s (τ (algebraMap KY ΩY b)))) at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      have hfix : (s⁻¹ * φ σ * s) (τ (algebraMap KY ΩY b)) = τ (algebraMap KY ΩY b) := by
        rw [← hh, galoisTransportHom_apply, τ.symm_apply_apply, AlgEquiv.commutes]
      have hfix' : φ σ (s (τ (algebraMap KY ΩY b))) = s (τ (algebraMap KY ΩY b)) := by
        apply s.symm.injective
        rw [s.symm_apply_apply]
        exact hfix
      rw [← hφ σ, hfix']
    | algebraMap a => exact σ.commutes a
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | inv a _ ha => rw [map_inv₀, ha]
    | mul a b _ _ ha hb => rw [map_mul, ha, hb]
  · intro hfix
    let σ' := (E).fixingSubgroupEquiv ⟨σ, (IntermediateField.mem_fixingSubgroup_iff _ _).mpr hfix⟩
    exact ⟨c σ', galoisTransportHom_coverCompletionHom ι φ hφ τ hτ s σ'⟩

/-- The Mackey summand is the action coinduced from the absolute Galois group of the local
extension. -/
private def coverCompletionMackeyIso (A : Action AddCommGrpCat.{v} Gal(ΩY/KY)) :
    coinducedAction r ((Action.res _ c).obj A) ≅
      mackeyCoinducedAction φ j (galoisTransportHom_injective τ hτ) A s := by
  let P := restrictInduceSubgroup φ j s
  have hP : (r).range = P :=
    (range_restrictScalarsHom_intermediateField F E).trans
      (restrictInduceSubgroup_eq_coverCompletionField_fixingSubgroup ι φ hφ τ hτ s).symm
  let e : Gal(ΩF/E) ≃* P := (MonoidHom.ofInjective
    (restrictScalarsHom_injective_intermediateField F E)).trans (MulEquiv.subgroupCongr hP)
  let conj := restrictInduceConj φ j (galoisTransportHom_injective τ hτ) s
  have hc : conj.comp e.toMonoidHom = c := by
    ext σ : 1
    apply galoisTransportHom_injective τ hτ
    exact (apply_restrictInduceConj φ j (galoisTransportHom_injective τ hτ) s (e σ)).trans
      (galoisTransportHom_coverCompletionHom ι φ hφ τ hτ s σ).symm
  let I := coinducedActionCongrDomain e P.subtype ((Action.res _ conj).obj A)
  change coinducedAction r ((Action.res _ (conj.comp e.toMonoidHom)).obj A) ≅ _ at I
  rwa [hc] at I

variable [IsSepClosure F ΩF] [Algebra.IsAlgebraic KX ΩX]

include hτ in
/-- The completion homomorphism to the absolute Galois group of the larger function field
is continuous when `φ` is continuous. -/
private lemma continuous_coverCompletionHom (hcont : Continuous φ) : Continuous c := by
  have hrs : Continuous r := (isClosedEmbedding_restrictScalarsHom F (K₁ := E) (Ω := ΩF)).continuous
  let f (σ : Gal(ΩF/E)) : (j).range := ⟨j (c σ), ⟨c σ, rfl⟩⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    simp only [galoisTransportHom_coverCompletionHom]
    exact (continuous_const.mul (hcont.comp hrs)).mul continuous_const
  have hinv := continuous_rangeInverse_galoisTransportHom τ hτ
  convert hinv.comp hf using 1
  ext σ : 1
  exact (InductionAlong.rangeInverse_apply j (galoisTransportHom_injective τ hτ) (c σ)).symm

end Cover

section Discreteness

variable {D H : Type*} [Group D] [Group H] [TopologicalSpace D] [TopologicalSpace H]
  [IsTopologicalGroup D] [CompactSpace D] [ZeroDimensionalSpace D]

private lemma coinducedAction_isDiscrete_open (i : H →* D) (hi : IsOpenMap i)
    (A : Action AddCommGrpCat.{v} H) [Finite A.V] (hA : Action.IsDiscreteModule A) :
    Action.IsDiscreteModule (coinducedAction i A) := by
  let U : Subgroup H := ⨅ m : A.V, A.stabilizer m
  have hU : IsOpen (U : Set H) := by
    change IsOpen ((⨅ m : A.V, A.stabilizer m : Subgroup H) : Set H)
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite hA
  have hOpen : IsOpen (U.map i : Set D) := by
    rw [Subgroup.coe_map]
    exact hi _ hU
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    hOpen (U.map i).one_mem
  intro b
  refine Subgroup.isOpen_mono (H₁ := V.toSubgroup) (fun d hd ↦ ?_) V.isOpen
  apply Action.mem_stabilizer.mpr
  apply Subtype.ext
  funext x
  let f : coinducedSubgroup i A := b
  obtain ⟨h, hh, he⟩ := hV (V.isNormal'.conj_mem d hd x)
  have hx : x * d = i h * x := by rw [he]; group
  change f.1 (x * d) = f.1 x
  exact (congrArg f.1 hx).trans ((f.2 h x).trans
    (Action.mem_stabilizer.mp (Subgroup.mem_iInf.mp hh (f.1 x))))

private lemma continuous_completionGaloisHom {C : Scheme.{u}} [IsIntegral C] {x : C}
    (c : PointCompletionChoice C x) : Continuous (completionGaloisHom c) := by
  unfold completionGaloisHom
  exact (isClosedEmbedding_restrictScalarsHom C.functionField).continuous.comp c.datum.φ.continuous

end Discreteness

section Global

private lemma fixed_action_res_eq_of_map {D D' H : Type*} [Group D] [Group D'] [Group H]
    (A : Action AddCommGrpCat.{v} H) (i : D →* H) (i' : D' →* H)
    (P : Subgroup D) (P' : Subgroup D') (h : P.map i = P'.map i') :
    Nat.card (actionFixedElements ((Action.res _ i).obj A) P) =
      Nat.card (actionFixedElements ((Action.res _ i').obj A) P') := by
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun m ↦ ?_
  change (∀ σ ∈ P, (A.ρ (i σ)).asHom.hom m = m) ↔
    ∀ σ ∈ P', (A.ρ (i' σ)).asHom.hom m = m
  calc
    _ ↔ ∀ g ∈ P.map i, (A.ρ g).asHom.hom m = m :=
      ⟨fun hm _ ⟨σ, hσ, e⟩ ↦ e ▸ hm σ hσ, fun hm σ hσ ↦ hm _ (Subgroup.mem_map_of_mem i hσ)⟩
    _ ↔ _ := by
      rw [h]
      exact ⟨fun hm σ hσ ↦ hm _ (Subgroup.mem_map_of_mem i' hσ),
        fun hm _ ⟨σ, hσ, e⟩ ↦ e ▸ hm σ hσ⟩

private lemma absoluteCardinalSwan_eq_cardinalSwan_of_map {F Ω H : Type*}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] [Group H]
    (A : Action AddCommGrpCat.{v} H) (i : Gal(Ω/F) →* H) (κ : Type*) [Field κ] [Finite κ]
    (i' : Gal(SeparableClosure (LaurentSeries κ)/LaurentSeries κ) →* H)
    (h : ∀ t : ℝ, 0 < t → (localAbsoluteUpperRamificationGroup F Ω t).map i =
      (localAbsoluteUpperRamificationGroup (LaurentSeries κ) (SeparableClosure (LaurentSeries κ))
        t).map i') :
    absoluteCardinalSwan F Ω ((Action.res _ i).obj A) = cardinalSwan A κ i' := by
  unfold absoluteCardinalSwan cardinalSwan
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  let P := localAbsoluteUpperRamificationGroup F Ω t
  let P' := localAbsoluteUpperRamificationGroup (LaurentSeries κ)
    (SeparableClosure (LaurentSeries κ)) t
  change Real.log ((Nat.card A.V : ℝ) / Nat.card (actionFixedElements ((Action.res _ i).obj A) P)) =
    Real.log ((Nat.card A.V : ℝ) / Nat.card (actionFixedElements ((Action.res _ i').obj A) P'))
  rw [fixed_action_res_eq_of_map A i i' P P' (h t ht)]

/-- The double-coset identification, the local arithmetic invariants and the transport
of upper ramification groups imply the Swan induction formula on curves. -/
def TorsionInducedCompletionSwanReductionStatement : Prop :=
  CoverPlaceDoubleCosetStatement.{u} → CoverCompletionInvariantsStatement.{u} →
    CoverCompletionUpperRamificationStatement.{u} → TorsionInducedCompletionSwanStatement.{u, v}

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 500000 in
/-- The finite-cover cardinality Swan formula from the arithmetic of its completions. -/
theorem torsionInducedCompletionSwanReduction :
    TorsionInducedCompletionSwanReductionStatement.{u, v} := by
  intro hD hI hR k _ _ X Y _ _ _ _ _ _ _ _ _ _ f _ hgen hsep
  let : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  let := (f.left.functionFieldMap hgen).hom.toAlgebra
  let : FiniteDimensional X.left.functionField Y.left.functionField :=
    f.left.finiteDimensional_functionField hgen
  intro τ hτ A hfinite hA x cx cy
  let F := LaurentSeries cx.datum.κ
  let Ω := SeparableClosure F
  let i := completionGaloisHom cx
  let j := galoisTransportHom τ hτ
  have hj := galoisTransportHom_injective τ hτ
  obtain ⟨s₀, hcosets, hvaluations⟩ := hD k X Y f hgen hsep τ hτ x cx cy
  let T := {y : Y.left.finitePoints // f.left y.1 = x.1}
  let : Fintype T := (Scheme.Hom.finite_finitePoints_fibre f.left x.1).fintype
  let s (t : T) := s₀ t.1
  have hs (g : Gal(SeparableClosure X.left.functionField/X.left.functionField)) :
      ∃! t : T, ∃ d : Gal(Ω/F), ∃ h : Gal(SeparableClosure Y.left.functionField/Y.left.functionField),
        g = i d * s t * j h := by
    obtain ⟨y, ⟨hy, d, h, he⟩, huniq⟩ := hcosets g
    refine ⟨⟨y, hy⟩, ⟨cx.datum.φ.symm d, h, ?_⟩, ?_⟩
    · change g = AlgEquiv.restrictScalarsHom _ (cx.datum.φ (cx.datum.φ.symm d)) * s₀ y * j h
      rwa [cx.datum.φ.apply_symm_apply]
    · rintro ⟨y', hy'⟩ ⟨d', h', he'⟩
      exact Subtype.ext (huniq y' ⟨hy', cx.datum.φ d', h', he'⟩)
  have hterm (t : T) :
      let B := mackeyCoinducedAction i j hj A (s t)
      IntegrableOn (absoluteCardinalSwanIntegrand F Ω B) (Set.Ioi 0) ∧
        (X.hom.degreeOver x.1 : ℝ) * absoluteCardinalSwan F Ω B =
          (Y.hom.degreeOver t.1.1 : ℝ) *
            (cardinalSwan A (cy t.1).datum.κ (completionGaloisHom (cy t.1)) +
              ((curveDifferentExponent f.left t.1.1 : ℤ) + 1 - f.left.ramificationIndex t.1.1 : ℤ) *
                Real.log (Nat.card A.V)) := by
    let E := pointCoverCompletionField cx τ (s t)
    have : FiniteDimensional F E := finiteDimensional_pointCoverCompletionField cx τ hτ (s t)
    let S := localTopologicalData F E
    let := S.topology
    let := S.valuativeRel
    let := S.valuativeExtension
    let := S.localField
    let r : Gal(Ω/E) →* Gal(Ω/F) := AlgEquiv.restrictScalarsHom F
    let c := pointCoverCompletionHom cx τ (s t)
    let A' := (Action.res _ c).obj A
    let W := coinducedAction r A'
    have hcont : Continuous c := continuous_coverCompletionHom cx.datum.ι i
      (completionGaloisHom_ι cx) τ hτ (s t) (continuous_completionGaloisHom cx)
    have hA' : Action.IsDiscreteModule A' := fun a ↦ (hA a).preimage hcont
    have : Finite A'.V := hfinite
    have hopen : IsOpenMap r := by
      have ho : IsOpen (r.range : Set Gal(Ω/F)) := by
        rw [range_restrictScalarsHom_intermediateField]
        exact E.fixingSubgroup_isOpen
      exact (Topology.IsOpenEmbedding.mk
        (isClosedEmbedding_restrictScalarsHom F (K₁ := E) (Ω := Ω)).isEmbedding ho).isOpenMap
    have hW : Action.IsDiscreteModule W := coinducedAction_isDiscrete_open r hopen A' hA'
    have : Finite W.V := coinducedActionFiniteOfFiniteIndex r A'
    let B := mackeyCoinducedAction i j hj A (s t)
    let e : W ≅ B :=
      coverCompletionMackeyIso cx.datum.ι i (completionGaloisHom_ι cx) τ hτ (s t) A
    let a := ((Action.forget _ _).mapIso e).addCommGroupIsoToAddEquiv
    have : Finite B.V := Finite.of_equiv W.V a.toEquiv
    have hB : Action.IsDiscreteModule B :=
      isDiscreteModule_of_surjective e.hom a.surjective hW
    refine ⟨integrable_absoluteCardinalSwanIntegrand B hB, ?_⟩
    have hWB : absoluteCardinalSwan F Ω W = absoluteCardinalSwan F Ω B :=
      cardinalSwan_congr e cx.datum.κ (MonoidHom.id _)
    rw [← hWB]
    let p := ringChar cx.datum.κ
    have : Fact p.Prime := ⟨CharP.prime_ringChar _⟩
    have : CharP F p := charP_of_injective_algebraMap
      (algebraMap cx.datum.κ F).injective p
    obtain ⟨δ, hδ, hsw⟩ := cardinalSwanInduction p F Ω E S A' hA'
    obtain ⟨he, hdeg, hdiff⟩ :=
      hI k X Y f hgen hsep τ hτ x cx (s t) t.1 t.2 (cy t.1) (hvaluations t.1 t.2)
    have hδeq : δ = curveDifferentExponent f.left t.1.1 :=
      SwanInduction.pow_maximalIdeal_injective S.Integers (hδ.symm.trans hdiff)
    have hAy : absoluteCardinalSwan E Ω A' =
        cardinalSwan A (cy t.1).datum.κ (completionGaloisHom (cy t.1)) :=
      absoluteCardinalSwan_eq_cardinalSwan_of_map A c _ (completionGaloisHom (cy t.1))
        (hR k X Y f hgen hsep τ hτ x cx (s t) t.1 t.2 (cy t.1) (hvaluations t.1 t.2))
    have he' : (localRamificationFactor F E : ℝ) = f.left.ramificationIndex t.1.1 := by
      exact_mod_cast he
    have hdeg' : (localResidueDegree F E : ℝ) * X.hom.degreeOver x.1 =
        Y.hom.degreeOver t.1.1 := by exact_mod_cast hdeg
    change (X.hom.degreeOver x.1 : ℝ) * absoluteCardinalSwan F Ω W = _
    rw [hsw, hAy, hδeq, he']
    push_cast
    rw [← mul_assoc, mul_comm (X.hom.degreeOver x.1 : ℝ), hdeg']
    rfl
  have hsum := absoluteCardinalSwan_mackey i j hj A s hs (fun t ↦ (hterm t).1)
  change (X.hom.degreeOver x.1 : ℝ) *
      absoluteCardinalSwan F Ω ((Action.res _ i).obj (coinducedAction j A)) = _
  rw [hsum, Finset.mul_sum, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun t _ ↦ (hterm t).2

end Global

end Langlands.Henniart.Laumon
