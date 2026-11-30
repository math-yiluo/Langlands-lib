import Langlands.BaseChange.TwistedLeviJacquetTensor
import Langlands.Representation.Parabolic.RefinedFiniteLengthFunctorProof
import Langlands.Representation.Parabolic.UpperRefinedJacquetAdmissibilityProof
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTwist

/-! # Exactness and finite length for the relative unnormalized Jacquet action -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric CuspidalSupport

universe v z w x

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData)
  {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
  (hCB : (B.flatten S).parabolic E.Carrier ≤ B.parabolic E.Carrier)
  {V : Type z} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (B.Levi E.Carrier) V)

set_option maxHeartbeats 800000 in
/-- The unnormalized relative quotient is the normalized refined quotient with
the positive half modulus restored, in the flattened Levi coordinates. -/
def relJacquetEquivTwist :
    (relJacquet hCB ρ).Equiv
      ((twist (T.refinedLeviHalfModulus B S) (T.normalizedRefinedJacquet B S ρ)).comp
        (flattenedLeviEquiv E.Carrier B S).toMonoidHom) :=
  Representation.Equiv.mk (relativeJacquetQuotientEquiv S ρ) fun m => by
    apply Representation.Coinvariants.hom_ext
    ext y
    change relativeJacquetQuotientEquiv S ρ
        (relJacquet hCB ρ m (relJacquetMk (B.flatten S) ρ y)) =
      (T.refinedLeviHalfModulus B S (flattenedLeviEquiv E.Carrier B S m) : ℂ) •
        T.normalizedRefinedJacquet B S ρ (flattenedLeviEquiv E.Carrier B S m)
          (relativeJacquetQuotientEquiv S ρ (relJacquetMk (B.flatten S) ρ y))
    rw [relJacquet_mk, relativeJacquetQuotientEquiv_mk, relativeJacquetQuotientEquiv_mk,
      relLeviSection_val_flatten E.Carrier B S]
    exact Parabolic.FirstAdjointness.refinedJacquetMk_levi T B S ρ _ y

variable {ρ}

set_option maxHeartbeats 800000 in
/-- Relative Jacquet quotients of admissible representations are admissible. -/
theorem relJacquet_isAdmissible :
    letI := T.topology
    IsAdmissible ρ → IsAdmissible (relJacquet hCB ρ) := by
  let := T.topology
  let := T.moduleTopology
  let : IsTopologicalRing E.Carrier := IsModuleTopology.isTopologicalRing (Padic p) E.Carrier
  intro hρ
  let e := flattenedLeviEquivContinuous E.Carrier B S
  have ha := Parabolic.isAdmissible_normalizedRefinedJacquet E T B S V ρ hρ
  have hb := (isAdmissible_twist_iff (T.refinedLeviHalfModulus B S)
    (T.normalizedRefinedJacquet B S ρ) (T.isOpen_ker_refinedLeviHalfModulus B S)).mpr ha
  exact isAdmissible_of_equiv (relJacquetEquivTwist T B S hCB ρ).symm
    (isAdmissible_comp_continuousMulEquiv _ e hb)

set_option maxHeartbeats 800000 in
/-- Relative Jacquet quotients of finite-length smooth representations are of
finite length. -/
theorem relJacquet_finiteLength :
    letI := T.topology
    ∀ (hρ : IsSmooth ρ), (SmoothRep.of ρ hρ).HasFiniteLength →
      IsFiniteLength (MonoidAlgebra ℂ ((B.flatten S).Levi E.Carrier))
        (relJacquet hCB ρ).asModule := by
  let := T.topology
  intro hρ hfin
  let e := flattenedLeviEquiv E.Carrier B S
  let J := T.normalizedRefinedJacquet B S ρ
  have hJ := Parabolic.RefinedFiniteLengthFunctorAssembly.jacquetFiniteLength E T n B S
    (SmoothRep.of ρ hρ) hfin
  have htwist := (finiteLength_twist_iff (T.refinedLeviHalfModulus B S) J).mpr hJ
  let eqv := relJacquetEquivTwist T B S hCB ρ
  exact FiniteLengthAssembly.finiteLength_of_injective eqv.toIntertwiningMap eqv.injective
    ((FiniteLengthAssembly.finiteLength_comp_surjective_iff _ e.toMonoidHom e.surjective).mp htwist)

variable {W : Type w} [AddCommGroup W] [Module ℂ W]
  {X : Type x} [AddCommGroup X] [Module ℂ X]
  {τ : Representation ℂ (B.Levi E.Carrier) W}
  {η : Representation ℂ (B.Levi E.Carrier) X}

private theorem relJacquetEquivTwist_map (a : ρ.IntertwiningMap τ)
    (y : RelJacquetModule (B.flatten S) ρ) :
    relJacquetEquivTwist T B S hCB τ (relJacquetMap hCB a y) =
      T.normalizedRefinedJacquetMap B S a (relJacquetEquivTwist T B S hCB ρ y) := by
  obtain ⟨v, rfl⟩ := Jacquet.mk_surjective (ρ.comp
    (relParabolic E.Carrier B (B.flatten S)).subtype)
    (relProjection E.Carrier B (B.flatten S)).ker y
  change relativeJacquetQuotientEquiv S τ (relJacquetMk _ _ (a v)) =
    T.normalizedRefinedJacquetMap B S a (relativeJacquetQuotientEquiv S ρ (relJacquetMk _ _ v))
  rw [relativeJacquetQuotientEquiv_mk, relativeJacquetQuotientEquiv_mk]
  rfl

set_option maxHeartbeats 800000 in
/-- The relative unnormalized Jacquet maps preserve a short exact sequence
whose middle representation is smooth. -/
theorem relJacquet_map_exact (i : ρ.IntertwiningMap τ) (q : τ.IntertwiningMap η) :
    letI := T.topology
    IsSmooth τ → Function.Injective i → Function.Surjective q →
    LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap →
      Function.Injective (relJacquetMap hCB i) ∧
        LinearMap.range (relJacquetMap hCB i).toLinearMap =
          LinearMap.ker (relJacquetMap hCB q).toLinearMap ∧
        Function.Surjective (relJacquetMap hCB q) := by
  let := T.topology
  intro hτ hi hq hex
  obtain ⟨hi', hex', hq'⟩ := RefinedJacquetLengthProof.map_exact T B S i q hτ hi hq hex
  let eρ := relJacquetEquivTwist T B S hCB ρ
  let eτ := relJacquetEquivTwist T B S hCB τ
  let eη := relJacquetEquivTwist T B S hCB η
  have hii (y : RelJacquetModule (B.flatten S) ρ) :
      eτ (relJacquetMap hCB i y) = T.normalizedRefinedJacquetMap B S i (eρ y) :=
    relJacquetEquivTwist_map T B S hCB i y
  have hqq (y : RelJacquetModule (B.flatten S) τ) :
      eη (relJacquetMap hCB q y) = T.normalizedRefinedJacquetMap B S q (eτ y) :=
    relJacquetEquivTwist_map T B S hCB q y
  refine ⟨fun a b hab => eρ.injective (hi' ?_), ?_, fun y => ?_⟩
  · change T.normalizedRefinedJacquetMap B S i (eρ a) =
      T.normalizedRefinedJacquetMap B S i (eρ b)
    rw [← hii, ← hii, hab]
  · ext y
    constructor
    · rintro ⟨a, ha⟩
      change relJacquetMap hCB i a = y at ha
      have hy : eτ y ∈ LinearMap.range (T.normalizedRefinedJacquetMap B S i).toLinearMap :=
        ⟨eρ a, (hii a).symm.trans (congrArg eτ ha)⟩
      rw [hex'] at hy
      exact LinearMap.mem_ker.mpr <| eη.injective <|
        (hqq y).trans ((LinearMap.mem_ker.mp hy).trans eη.toLinearEquiv.map_zero.symm)
    · intro hy
      have hy' : eτ y ∈ LinearMap.ker (T.normalizedRefinedJacquetMap B S q).toLinearMap := by
        exact LinearMap.mem_ker.mpr <|
          (hqq y).symm.trans ((congrArg eη (LinearMap.mem_ker.mp hy)).trans
            eη.toLinearEquiv.map_zero)
      rw [← hex'] at hy'
      obtain ⟨a, ha⟩ := hy'
      obtain ⟨b, rfl⟩ := eρ.surjective a
      exact ⟨b, eτ.injective ((hii b).trans ha)⟩
  · obtain ⟨a, ha⟩ := hq' (eη y)
    obtain ⟨b, rfl⟩ := eτ.surjective a
    exact ⟨b, eη.injective ((hqq b).trans ha)⟩

end Langlands.BaseChange.TwistedLeviPaleyWiener
