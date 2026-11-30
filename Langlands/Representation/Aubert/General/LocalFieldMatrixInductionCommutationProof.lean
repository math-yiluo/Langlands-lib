import Langlands.Representation.Aubert.General.LocalFieldMatrixInductionCommutationStatement
import Langlands.Representation.Aubert.General.LocalFieldRefinedParabolicPreservationProof
import Langlands.Representation.Aubert.General.LocalFieldMatrixGeometricGrothendieckProof
import Langlands.Representation.Aubert.General.LocalFieldMatrixInducedWeylProof
import Langlands.Representation.Geometric.InducedPieceGrothendieck
import Langlands.Representation.Geometric.RefinementSolomonRegrouping
import Langlands.Representation.Induction.SingleBlock

/-! Actual induction commutation for the matrix Aubert operator. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Langlands.Aubert.General.RationalPointFamily.GL

open GeneralLinear Geometric CuspidalSupport SmoothRep Parabolic
open SmoothRep.FiniteLengthGrothendieckGroup

universe u v

variable {F : Type u} [Field F] (T : LocalFieldData F) {n : ℕ}

private theorem iteratedInductionClass_eq_flattened
    (B : BlockShape n) (S : BlockRefinement B) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (A : SmoothRep.{0, u, max (u + 1) v} ℂ (refinedLevi F B S)),
      let I := (T.normalizedParabolicInductionFunctor B).obj
        ((T.normalizedRefinedInductionFunctor B S).obj A)
      let J := (T.normalizedParabolicInductionFunctor (B.flatten S)).obj
        (SmoothRep.pullback (flattenedLeviEquivContinuous F B S) A)
      ∀ (hI : I.HasFiniteLength) (hJ : J.HasFiniteLength),
        ofRepresentation I hI = ofRepresentation J hJ := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.generalLinearTopologicalGroup n
  let := T.leviTopologicalGroup B
  intro A I J hI hJ
  refine ofRepresentation_eq_of_equiv hI hJ ?_
  change (T.normalizedParabolicInduced B (T.normalizedRefinedInduced B S A.representation)).Equiv
    (T.normalizedParabolicInduced (B.flatten S)
      (A.representation.comp (flattenedLeviEquiv F B S).toMonoidHom))
  exact (iteratedInductionEquivComposed T B S A).trans
    (composedInductionEquivFlattened T B S A.representation).some

/-- Iterated normalized induction on exact classes is induction after the
flattened Levi pullback. -/
theorem localFieldIteratedInductionMap_eq_flattened (B : BlockShape n) (S : BlockRefinement B)
    (h : LocalFieldMatrixParabolicExactLength.{u, v} T n)
    (hR : LocalFieldMatrixRefinementExactLength.{u, v} T B) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    let i (C : BlockShape n) := map (T.normalizedParabolicInductionFunctor C) (h C).1 (h C).2.1
    let iR := map (T.normalizedRefinedInductionFunctor B S) (hR S).1 (hR S).2.1
    (i B).comp iR = (i (B.flatten S)).comp
      (flattenedLeviK0.{u, max (u + 1) v} F B S).toLinearMap := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro i iR
  apply hom_ext_object ℂ (refinedLevi F B S)
  intro A
  let L := SmoothRep.pullback (flattenedLeviEquivContinuous F B S) A.val
  have hL : L.HasFiniteLength :=
    pullbackFunctor_preservesFiniteLength (flattenedLeviEquivContinuous F B S) A.val A.property
  change i B (iR (ofRepresentation A.val A.property)) =
    i (B.flatten S) (flattenedLeviK0.{u, max (u + 1) v} F B S
      (ofRepresentation A.val A.property))
  rw [flattenedLeviK0_finiteLengthClass.{u, max (u + 1) v} F B S A.val A.property hL]
  simp only [i, iR, BlockShape.finiteLengthClass, map_ofRepresentation]
  exact iteratedInductionClass_eq_flattened.{u, v} T B S A.val _ _

private theorem inductionMap_eq_conjugated (B C : BlockShape n) (w : Equiv.Perm (Fin n))
    (hw : ConjugatesLevi (F := F) B C w) (h : LocalFieldMatrixParabolicExactLength.{u, v} T n) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    let i (D : BlockShape n) := map (T.normalizedParabolicInductionFunctor D) (h D).1 (h D).2.1
    i B = (i C).comp (leviTransportK0.{u, max (u + 1) v} F B C w hw).toLinearMap := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro i
  apply hom_ext_object ℂ (B.Levi F)
  intro A
  obtain ⟨hI, hJ, hEq⟩ := localFieldMatrixInducedWeyl.{u, v} F T n B C w hw A.val A.property
  let Q := (transportFunctor B C w hw).obj A.val
  have hQ : Q.HasFiniteLength := transportFunctor_preservesFiniteLength F B C w hw A.val A.property
  let W := leviTransportK0.{u, max (u + 1) v} F B C w hw
  have hW : W (ofRepresentation A.val A.property) = ofRepresentation Q hQ :=
    leviTransportK0_finiteLengthClass.{u, max (u + 1) v} F B C w hw A.val A.property hQ
  change i B (ofRepresentation A.val A.property) =
    i C (W (ofRepresentation A.val A.property))
  rw [hW]
  simp only [i, map_ofRepresentation]
  exact hEq

/-- In the ambient exact group, induction of a transported refined class
equals induction of the corresponding source refinement. -/
theorem localFieldTransportedInductionClass_eq_source
    (B C : BlockShape n) (w : Equiv.Perm (Fin n))
    (S : BlockRefinement B) (R : BlockRefinement C)
    (hS : sourceLevi F B C w = refinedLevi F B S)
    (hR : sourceLevi F C B w⁻¹ = refinedLevi F C R)
    (h : LocalFieldMatrixParabolicExactLength.{u, v} T n)
    (hb : LocalFieldMatrixRefinementExactLength.{u, v} T B)
    (hc : LocalFieldMatrixRefinementExactLength.{u, v} T C) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    let i (D : BlockShape n) := map (T.normalizedParabolicInductionFunctor D) (h D).1 (h D).2.1
    let iB := map (T.normalizedRefinedInductionFunctor B S) (hb S).1 (hb S).2.1
    let iC := map (T.normalizedRefinedInductionFunctor C R) (hc R).1 (hc R).2.1
    let t := refinedIntersectionTransportK0.{u, max (u + 1) v} F B C w S R hS hR
    ∀ x, i C (iC (t x)) = i B (iB x) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro i iB iC t x
  let hw := conjugatesLevi_flattened_intersections F B C w S R hS hR
  let cB := flattenedLeviK0.{u, max (u + 1) v} F B S
  let cC := flattenedLeviK0.{u, max (u + 1) v} F C R
  let cW := leviTransportK0.{u, max (u + 1) v} F (B.flatten S) (C.flatten R) w hw
  have hMiddle := flattenedLeviK0_comp_refinedIntersectionTransportK0.{u, max (u + 1) v}
    F B C w S R hS hR hw
  have hWeyl := inductionMap_eq_conjugated T (B.flatten S) (C.flatten R) w hw h
  calc
    _ = i (C.flatten R) (cC (t x)) :=
      LinearMap.congr_fun (localFieldIteratedInductionMap_eq_flattened T C R h hc) (t x)
    _ = i (C.flatten R) (cW (cB x)) :=
      congrArg (i (C.flatten R)) (LinearMap.congr_fun hMiddle x)
    _ = i (B.flatten S) (cB x) := (LinearMap.congr_fun hWeyl (cB x)).symm
    _ = _ := (LinearMap.congr_fun (localFieldIteratedInductionMap_eq_flattened T B S h hb) x).symm

/-- The class of the actual geometric piece is the composite of refined Jacquet
restriction, inverse intersection transport, and refined induction. -/
theorem localFieldGeometricPieceClass_eq_refined
    (B C : BlockShape n) (w : Equiv.Perm (Fin n))
    (S : BlockRefinement B) (R : BlockRefinement C)
    (hS : sourceLevi F B C w = refinedLevi F B S)
    (hR : sourceLevi F C B w⁻¹ = refinedLevi F C R)
    (hb : LocalFieldMatrixRefinementExactLength.{u, v} T B)
    (hc : LocalFieldMatrixRefinementExactLength.{u, v} T C) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (A : SmoothRep.{0, u, max (u + 1) v} ℂ (B.Levi F)) (hA : A.HasFiniteLength),
      let P := AllField.CuspidalSupport.geometricPieceSmoothFunctor F T B C w S R hS hR
      let r := map (T.normalizedRefinedJacquetFunctor B S) (hb S).2.2.1 (hb S).2.2.2
      let t := refinedIntersectionTransportK0.{u, max (u + 1) v} F B C w S R hS hR
      let i := map (T.normalizedRefinedInductionFunctor C R) (hc R).1 (hc R).2.1
      ∀ (hP : (P.obj A).HasFiniteLength),
        ofRepresentation (P.obj A) hP = i (t (r (ofRepresentation A hA))) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro A hA P r t i hP
  let J := (T.normalizedRefinedJacquetFunctor B S).obj A
  let M := (refinedIntersectionTransportFunctor F B C w S R hS hR).obj J
  have hJ : J.HasFiniteLength := (hb S).2.2.1 A hA
  have hM : M.HasFiniteLength :=
    refinedIntersectionTransportFunctor_preservesFiniteLength F B C w S R hS hR J hJ
  have eR : r (ofRepresentation A hA) = ofRepresentation J hJ := map_ofRepresentation _ _ _ A hA
  have eT : t (ofRepresentation J hJ) = ofRepresentation M hM :=
    refinedIntersectionTransportK0_finiteLengthClass.{u, max (u + 1) v}
      F B C w S R hS hR J hJ hM
  have eI : i (ofRepresentation M hM) =
      ofRepresentation ((T.normalizedRefinedInductionFunctor C R).obj M) ((hc R).1 M hM) :=
    map_ofRepresentation _ _ _ M hM
  rw [eR, eT, eI]
  rfl

private theorem inductionCommutation_positive (hn : 0 < n) (B : BlockShape n)
    (h : LocalFieldMatrixParabolicExactLength.{u, v} T n)
    (hR : LocalFieldMatrixRefinementExactLength.{u, v} T B) :
    letI := T.topology
    let i := map (T.normalizedParabolicInductionFunctor B) (h B).1 (h B).2.1
    (localFieldMatrixAlternatingOperator T n h).comp i =
      i.comp (localFieldMatrixRefinedAlternatingOperator T B hR) := by
  classical
  let := T.topology
  let _ : Fintype (BlockShape n) := Fintype.ofFinite _
  let _ : Fintype (BlockRefinement B) := Fintype.ofFinite _
  let _ (C : BlockShape n) : Fintype (MinimalRepresentatives B C) := Fintype.ofFinite _
  choose S R hS hR' m e hClass using
    fun C => localFieldMatrixGeometricGrothendieck.{u, v} F T n hn B C
  apply hom_ext_object ℂ (B.Levi F)
  intro A
  let i (C : BlockShape n) := map (T.normalizedParabolicInductionFunctor C) (h C).1 (h C).2.1
  let r (C : BlockShape n) := map (T.normalizedJacquetFunctor C) (h C).2.2.1 (h C).2.2.2
  let iR (Q : BlockRefinement B) :=
    map (T.normalizedRefinedInductionFunctor B Q) (hR Q).1 (hR Q).2.1
  let rR (Q : BlockRefinement B) :=
    map (T.normalizedRefinedJacquetFunctor B Q) (hR Q).2.2.1 (hR Q).2.2.2
  let x := ofRepresentation A.val A.property
  let f (Q : BlockRefinement B) := i B (iR Q (rR Q x))
  change localFieldMatrixAlternatingOperator T n h (i B x) =
    i B (localFieldMatrixRefinedAlternatingOperator T B hR x)
  unfold localFieldMatrixAlternatingOperator localFieldMatrixRefinedAlternatingOperator
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  change (∑ C : BlockShape n, (-1 : ℤ) ^ (n - C.length) • i C (r C (i B x))) =
    i B (∑ Q : BlockRefinement B, (-1 : ℤ) ^ refinementSignExponent B Q • iR Q (rR Q x))
  calc
    _ = refinementSignedSum B S f := by
      unfold refinementSignedSum
      refine Finset.sum_congr rfl fun C _ => ?_
      let P (j : Fin (m C)) := AllField.CuspidalSupport.geometricPieceSmoothFunctor F T B C
        (e C j).val (S C (e C j)) (R C (e C j)) (hS C (e C j)).2.1 (hR' C (e C j)).2.1
      obtain ⟨hJ, hP, hEq⟩ := hClass C A.val A.property
      change ofRepresentation ((T.normalizedJacquetFunctor C).obj
        ((T.normalizedParabolicInductionFunctor B).obj A.val)) hJ =
          ∑ j : Fin (m C), ofRepresentation ((P j).obj A.val) (hP j) at hEq
      have hEval : r C (i B x) =
          ofRepresentation ((T.normalizedJacquetFunctor C).obj
            ((T.normalizedParabolicInductionFunctor B).obj A.val)) hJ := by
        simp only [r, i, x, map_ofRepresentation]
      rw [hEval, hEq, map_sum]
      congr 1
      calc
        _ = ∑ j : Fin (m C), f (S C (e C j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          let w := e C j
          let hc : LocalFieldMatrixRefinementExactLength.{u, v} T C :=
            fun U => localFieldRefinedParabolicPreservation F T n C U
          have hP' := localFieldGeometricPieceClass_eq_refined T B C w.val
            (S C w) (R C w) (hS C w).2.1 (hR' C w).2.1 hR hc A.val A.property (hP j)
          have he := localFieldTransportedInductionClass_eq_source T B C w.val
            (S C w) (R C w) (hS C w).2.1 (hR' C w).2.1 h hR hc (rR (S C w) x)
          exact (congrArg (i C) hP').trans he
        _ = _ := Fintype.sum_equiv (e C) _ _ fun _ => rfl
    _ = ∑ Q : BlockRefinement B, (-1 : ℤ) ^ refinementSignExponent B Q • f Q :=
      refinementSignedSum_eq_refinement_sum F B S (fun C w => (hS C w).2.1) f
    _ = _ := by simp only [map_sum, map_smul, f]

private def trivialInductionCoinvariantEquiv {G H : Type u} [Group G] [Group H]
    [Subsingleton G] [Subsingleton H] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (P : Subgroup G) (N : Subgroup H) (ρ : Representation ℂ H V)
    (σ : Representation ℂ P (Jacquet.Coinvariants ρ N)) (τ : Representation ℂ G V) :
    (Induction.smoothInduced P σ).Equiv τ := by
  have hP : P = ⊤ := by
    apply top_unique
    intro g _
    rw [Subsingleton.elim g 1]
    exact P.one_mem
  let η := Representation.trivial ℂ G (Jacquet.Coinvariants ρ N)
  let e := Induction.smoothInducedTopEquiv P hP σ η
    (fun p => by
      change σ p = 1
      rw [Subsingleton.elim p 1, map_one])
    (fun _ => ⟨⊤, fun _ => rfl⟩)
  let q : Jacquet.Coinvariants ρ N ≃ₗ[ℂ] V :=
    { __ := Jacquet.lift ρ N LinearMap.id (fun n => by
        change LinearMap.id ∘ₗ ρ n.val = LinearMap.id
        rw [Subsingleton.elim n.val 1, map_one]
        rfl)
      invFun := Jacquet.mk ρ N
      left_inv := fun y => by
        obtain ⟨x, rfl⟩ := Jacquet.mk_surjective ρ N y
        rfl
      right_inv := fun _ => rfl }
  refine Representation.Equiv.mk (e.toLinearEquiv.trans q) ?_
  intro g
  rw [Subsingleton.elim g 1, map_one, map_one]
  rfl

private theorem rankZeroBlockShape_eq (B C : BlockShape 0) : B = C := by
  have hB : B.length = 0 := Nat.eq_zero_of_le_zero B.length_le
  have hC : C.length = 0 := Nat.eq_zero_of_le_zero C.length_le
  rcases B with ⟨l, s, hp, hs⟩
  rcases C with ⟨l', s', hp', hs'⟩
  dsimp only at hB hC
  subst l
  subst l'
  have h : s = s' := funext fun i => i.elim0
  subst s'
  rfl

private theorem ambientInductionJacquet_rankZero (B : BlockShape 0)
    (h : LocalFieldMatrixParabolicExactLength.{u, v} T 0) :
    letI := T.topology
    (map (T.normalizedParabolicInductionFunctor B) (h B).1 (h B).2.1).comp
      (map (T.normalizedJacquetFunctor B) (h B).2.2.1 (h B).2.2.2) = LinearMap.id := by
  let := T.topology
  let := T.generalLinearTopologicalGroup 0
  let : Subsingleton (GeneralLinear 0 F) :=
    ⟨fun _ _ => Units.ext (Matrix.ext fun i _ => i.elim0)⟩
  apply hom_ext_object ℂ (GeneralLinear 0 F)
  intro A
  let x := ofRepresentation A.val A.property
  change map (T.normalizedParabolicInductionFunctor B) (h B).1 (h B).2.1
    (map (T.normalizedJacquetFunctor B) (h B).2.2.1 (h B).2.2.2 x) = x
  simp only [x, map_ofRepresentation]
  refine ofRepresentation_eq_of_equiv _ A.property ?_
  let ρ := A.val.representation
  let σ := twist (T.parabolicHalfModulus B)
    ((T.normalizedJacquet B ρ).comp (B.leviProjection F))
  exact trivialInductionCoinvariantEquiv (B.parabolic F) (B.unipotentRadical F)
    (ρ.comp (B.parabolic F).subtype) σ ρ

private theorem refinedInductionJacquet_rankZero (B : BlockShape 0) (S : BlockRefinement B)
    (h : LocalFieldMatrixRefinementExactLength.{u, v} T B) :
    letI := T.topology
    (map (T.normalizedRefinedInductionFunctor B S) (h S).1 (h S).2.1).comp
      (map (T.normalizedRefinedJacquetFunctor B S) (h S).2.2.1 (h S).2.2.2) = LinearMap.id := by
  let := T.topology
  let := T.leviTopologicalGroup B
  let : IsEmpty (Fin B.length) :=
    ⟨fun i => Nat.not_lt_zero i.val (lt_of_lt_of_le i.isLt B.length_le)⟩
  let : Subsingleton (B.Levi F) := inferInstance
  apply hom_ext_object ℂ (B.Levi F)
  intro A
  let x := ofRepresentation A.val A.property
  change map (T.normalizedRefinedInductionFunctor B S) (h S).1 (h S).2.1
    (map (T.normalizedRefinedJacquetFunctor B S) (h S).2.2.1 (h S).2.2.2 x) = x
  simp only [x, map_ofRepresentation]
  refine ofRepresentation_eq_of_equiv _ A.property ?_
  let ρ := A.val.representation
  let r := normalizedRefinedJacquetOf B S (T.refinedLeviModulus B S) ρ
  let σ := twist (T.refinedParabolicHalfModulus B S) (r.comp (refinedLeviProjection F B S))
  exact trivialInductionCoinvariantEquiv (refinedParabolic F B S)
    (refinedUnipotent F B S) ρ σ ρ

/-- The all-field unadjusted ambient operator is the identity in rank zero. -/
theorem localFieldMatrixAlternatingOperator_rankZero
    (h : LocalFieldMatrixParabolicExactLength.{u, v} T 0) :
    letI := T.topology
    localFieldMatrixAlternatingOperator T 0 h = LinearMap.id := by
  let := T.topology
  let B : BlockShape 0 := ⟨0, Fin.elim0, fun i => i.elim0, by simp⟩
  let : Unique (BlockShape 0) := ⟨⟨B⟩, fun C => rankZeroBlockShape_eq C B⟩
  let : Fintype (BlockShape 0) := Fintype.ofFinite _
  unfold localFieldMatrixAlternatingOperator
  simp only [Nat.zero_sub, pow_zero, one_smul, Finset.univ_unique, Finset.sum_singleton]
  exact ambientInductionJacquet_rankZero.{u, v} T default h

private theorem refinedAlternatingOperator_rankZero (B : BlockShape 0)
    (h : LocalFieldMatrixRefinementExactLength.{u, v} T B) :
    letI := T.topology
    localFieldMatrixRefinedAlternatingOperator T B h = LinearMap.id := by
  let := T.topology
  let : IsEmpty (Fin B.length) :=
    ⟨fun i => Nat.not_lt_zero i.val (lt_of_lt_of_le i.isLt B.length_le)⟩
  let : Unique (BlockRefinement B) :=
    ⟨⟨fun i => isEmptyElim i⟩, fun _ => Subsingleton.elim _ _⟩
  let : Fintype (BlockRefinement B) := Fintype.ofFinite _
  unfold localFieldMatrixRefinedAlternatingOperator
  simp only [refinementSignExponent_eq, Nat.zero_sub, pow_zero, one_smul,
    Finset.univ_unique, Finset.sum_singleton]
  exact refinedInductionJacquet_rankZero.{u, v} T B default h

/-- Actual normalized induction intertwines the two all-field Aubert
operators on exact Grothendieck groups. -/
theorem localFieldMatrixInductionCommutation : LocalFieldMatrixInductionCommutationStatement.{u, v} := by
  intro F _ T n B
  let := T.topology
  have h := localFieldMatrixParabolicPreservation.{u, v} F T n
  have hR : LocalFieldMatrixRefinementExactLength.{u, v} T B :=
    fun S => localFieldRefinedParabolicPreservation.{u, v} F T n B S
  refine ⟨h, hR, ?_⟩
  cases n with
  | zero =>
    simp only [localFieldMatrixAlternatingOperator_rankZero, refinedAlternatingOperator_rankZero,
      LinearMap.id_comp, LinearMap.comp_id]
  | succ n => exact inductionCommutation_positive T (Nat.succ_pos n) B h hR

end Langlands.Aubert.General.RationalPointFamily.GL
