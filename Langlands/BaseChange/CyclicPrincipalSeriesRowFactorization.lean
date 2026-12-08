import Langlands.BaseChange.CyclicPrincipalSeriesHom
import Langlands.BaseChange.CyclicRankOneSegmentHead
import Langlands.Representation.Parabolic.OrderedRefinementTensorInduction
import Langlands.Representation.Induction.BlockEquivalence
import Langlands.Representation.Classification.IrreducibleProductEmbedding
import Langlands.Representation.Classification.JuxtaposedJacquetImage
import Langlands.Representation.RankinSelberg.InducedWhittakerQuotient
import Langlands.Representation.Classification.RegularLanglandsHeadReduction

/-! # Regrouping principal series along rows and factoring a regular intertwiner -/

noncomputable section

namespace Langlands.BaseChange.CyclicPrincipalSeriesRowFactorization

open GeneralLinear Unramified Unramified.SphericalExistence Parabolic ValuativeRel
open Conductor.UnramifiedPrincipalSeries (principalSeries PrincipalSeries IsResidueCardinality principalSeries_smooth)
open CyclicRankOneSegmentHead (HasSurjectionEmbedding)

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

variable {ϖ : F.Carrierˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F.Carrier) q) {m d r : ℕ}

/-- The ordered shape with `r` rows of size `d+1`. -/
abbrev rowShape (h : m + 1 = r * (d + 1)) : BlockShape (m + 1) :=
  (BlockShape.uniform r (d + 1) (Nat.succ_pos d)).rankCast h.symm

/-- Restriction of the inducing tuple to the diagonal coordinates of row `i`. -/
def rowTuple (h : m + 1 = r * (d + 1)) (z : Fin (m + 1) → ℂˣ) (i : Fin r) :
    Fin (d + 1) → ℂˣ := z ∘ (rowShape h).index i

private theorem row_index_compatibility (D : BlockShape (m + 1))
    (i : Fin D.length) (j : Fin (D.size i)) (x : Fin 1) :
    D.index i ((BlockShape.singletons (D.size i)).index j x) =
      (BlockShape.singletons (m + 1)).index (D.indexEquiv ⟨i, j⟩) x := by
  rw [BlockShape.singletons_index, BlockShape.singletons_index]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def rowProductEquiv (h : m + 1 = r * (d + 1)) (z : Fin (m + 1) → ℂˣ) :
    (principalSeriesOfTuple F z).Equiv
      ((T).normalizedProductInduced (rowShape h)
        (fun i => principalSeriesOfTuple F (rowTuple h z i))) := by
  let B := BlockShape.singletons (m + 1)
  let D := rowShape h
  let S : Geometric.BlockRefinement D := fun i => BlockShape.singletons (D.size i)
  let e : ((i : Fin D.length) × Fin (S i).length) ≃ Fin B.length := D.indexEquiv
  let hs : ∀ a, (S a.1).size a.2 = B.size (e a) := fun _ => rfl
  have hc : ∀ i j x, D.index i ((S i).index j x) = B.index (e ⟨i, j⟩) (Fin.cast (hs ⟨i, j⟩) x) :=
    row_index_compatibility D
  let X (i : Fin B.length) : SmoothRep.{0, u, 0} ℂ (GeneralLinear (B.size i) F.Carrier) :=
    SmoothRep.of (blockCharacters F z i) (blockCharacters_isAdmissible F z i).1
  let Y (i : Fin D.length) (j : Fin (S i).length) :
      SmoothRep.{0, u, 0} ℂ (GeneralLinear ((S i).size j) F.Carrier) :=
    SmoothRep.of (blockCharacters F (rowTuple h z i) j)
      (blockCharacters_isAdmissible F (rowTuple h z i) j).1
  have hA : orderedRefinementTensorFactors F T B D S e hs X =
      (fun i => FiniteTensor.externalSmoothObject (Y i)) := by
    funext i
    apply congrArg FiniteTensor.externalSmoothObject
    funext j
    rfl
  let E := Eq.ndrec
    (motive := fun Z : RefinedInductionTensor.Factors.{u, 0} F T D S =>
      ((T).normalizedProductInduced B (fun i => (X i).representation)).Equiv
        ((T).normalizedParabolicInduced D
        (RefinedInductionTensor.externalRepresentation F T D S Z)))
    (orderedRefinementTensorInductionEquiv F T B D S e hs hc X) hA
  let Z := fun i => FiniteTensor.externalSmoothObject (Y i)
  let Ein (i : Fin D.length) :
      (RefinedInductionTensor.blockRepresentations F T D S Z i).Equiv
        (principalSeriesOfTuple F (rowTuple h z i)) :=
    Representation.Equiv.refl _
  let E' := (T).normalizedProductInducedEquiv D Ein
  exact E.trans E'

set_option backward.isDefEq.respectTransparency false in
/-- The scalar principal series is the normalized product of the scalar principal
series of its consecutive row tuples. -/
def scalarPrincipalSeriesRowEquiv (h : m + 1 = r * (d + 1)) (z : Fin (m + 1) → ℂˣ) :
    (principalSeries hϖ m hq z).Equiv
      ((T).normalizedProductInduced (rowShape h)
        (fun i => principalSeries hϖ d hq (rowTuple h z i))) :=
  (scalarPrincipalSeriesEquiv F hϖ hq z).trans ((rowProductEquiv F h z).trans
    ((T).normalizedProductInducedEquiv (rowShape h) (fun i =>
      (scalarPrincipalSeriesEquiv F hϖ hq (rowTuple h z i)).symm)))

set_option backward.isDefEq.respectTransparency false in
private theorem induced_hasSurjectionEmbedding
    (h : m + 1 = r * (d + 1)) (z y : Fin (m + 1) → ℂˣ)
    (J : Fin r → SmoothRep.{0, u, v} ℂ (GeneralLinear (d + 1) F.Carrier))
    (hrow : ∀ i, HasSurjectionEmbedding
      (principalSeries hϖ d hq (rowTuple h z i)) (J i).representation
      (principalSeries hϖ d hq (rowTuple h y i))) :
    HasSurjectionEmbedding (principalSeries hϖ m hq z)
      ((T).normalizedProductInduced (rowShape h) (fun i => (J i).representation))
      (principalSeries hϖ m hq y) := by
  classical
  choose f j hf hj using hrow
  let B := rowShape h
  let Q := (T).normalizedProductInducedMap B f
  let I := (T).normalizedProductInducedMap B j
  have hQ : Function.Surjective Q :=
    (T).normalizedProductInducedMap_surjective B _ _
      (fun i => principalSeries_smooth hϖ d hq (rowTuple h z i)) (fun i => (J i).isSmooth) f hf
  have hI : Function.Injective I :=
    (T).normalizedParabolicInducedMap_injective B _ (FiniteTensor.externalMap_injective j hj)
  let E := scalarPrincipalSeriesRowEquiv F hϖ hq h z
  let E' := (scalarPrincipalSeriesRowEquiv F hϖ hq h y).symm
  exact ⟨Q.comp E.toIntertwiningMap, E'.toIntertwiningMap.comp I,
    hQ.comp E.surjective, E'.injective.comp hI⟩

section Proportionality

variable {H : Type*} [Group H] {X P Y : Type*}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup P] [Module ℂ P] [AddCommGroup Y] [Module ℂ Y]
  {ρ : Representation ℂ H X} {π : Representation ℂ H P} {σ : Representation ℂ H Y}

private theorem exists_factorization_of_proportionality (hP : Nontrivial P)
    (A : ρ.IntertwiningMap σ)
    (h : HasSurjectionEmbedding ρ π σ)
    (huniq : ∀ f : ρ.IntertwiningMap σ, ∃ a : ℂ, f = a • A) :
    ∃ (q : ρ.IntertwiningMap π) (j : π.IntertwiningMap σ),
      Function.Surjective q ∧ Function.Injective j ∧ A = j.comp q := by
  let := hP
  obtain ⟨q, j, hq, hj⟩ := h
  obtain ⟨a, ha⟩ := huniq (j.comp q)
  have ha0 : a ≠ 0 := by
    intro hzero
    obtain ⟨x, hx⟩ := exists_ne (0 : P)
    obtain ⟨y, rfl⟩ := hq x
    apply hx
    apply hj
    have he := DFunLike.congr_fun ha y
    change j (q y) = a • A y at he
    simpa only [hzero, zero_smul, map_zero] using he
  refine ⟨q, a⁻¹ • j, hq, ?_, ?_⟩
  · intro x y he
    apply hj
    exact (smul_right_injective Y (inv_ne_zero ha0)) he
  · apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    have he := DFunLike.congr_fun ha x
    change j (q x) = a • A x at he
    change A x = a⁻¹ • j (q x)
    rw [he, inv_smul_smul₀ ha0]

end Proportionality

/-- An injective second map in a quotient factorization identifies the middle
representation with the image of the composite. -/
theorem nonempty_image_equiv_of_factorization
    {H : Type*} [Group H] {X P Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ H X} {π : Representation ℂ H P} {σ : Representation ℂ H Y}
    (A : ρ.IntertwiningMap σ) (q : ρ.IntertwiningMap π) (j : π.IntertwiningMap σ)
    (hq : Function.Surjective q) (hj : Function.Injective j) (hA : A = j.comp q) :
    Nonempty (A.range.toRepresentation.Equiv π) := by
  have he : A.range = j.range := by
    apply Subrepresentation.toSubmodule_injective
    ext x
    change (∃ v, A v = x) ↔ (∃ v, j v = x)
    rw [hA]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨q v, rfl⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨a, rfl⟩ := hq v
      exact ⟨a, rfl⟩
  rw [he]
  exact ⟨(Classification.JuxtaposedShuffle.rangeEquivOfInjective j hj).symm⟩

/-- For regular permuted tuples, a nonzero intertwiner factors through the normalized
product of the row subquotients, with surjective first map and injective second map. -/
theorem exists_row_factorization (h : m + 1 = r * (d + 1))
    (z : Fin (m + 1) → ℂˣ) (hz : Function.Injective z) (w : Equiv.Perm (Fin (m + 1)))
    (J : Fin r → SmoothRep.{0, u, v} ℂ (GeneralLinear (d + 1) F.Carrier))
    (hJ : ∀ i, Nontrivial (J i))
    (hrow : ∀ i, HasSurjectionEmbedding
      (principalSeries hϖ d hq (rowTuple h z i)) (J i).representation
      (principalSeries hϖ d hq (rowTuple h (z ∘ w) i)))
    (A : (principalSeries hϖ m hq z).IntertwiningMap (principalSeries hϖ m hq (z ∘ w)))
    (hA : A ≠ 0) :
    let P := (T).normalizedProductInduced (rowShape h) (fun i => (J i).representation)
    ∃ (q : (principalSeries hϖ m hq z).IntertwiningMap P)
      (j : P.IntertwiningMap (principalSeries hϖ m hq (z ∘ w))),
      Function.Surjective q ∧ Function.Injective j ∧ A = j.comp q := by
  have hP : Nontrivial ((T).normalizedProductInductionFunctor (rowShape h) |>.obj J) :=
    RegularHeadExistence.nontrivial_normalizedProductInduction T (rowShape h) J hJ
  exact exists_factorization_of_proportionality hP A
    (induced_hasSurjectionEmbedding F hϖ hq h z (z ∘ w) J hrow)
    (fun f => CyclicPrincipalSeriesHom.scalarPrincipalSeries_exists_smul_eq F hϖ hq z hz w A f hA)

end Langlands.BaseChange.CyclicPrincipalSeriesRowFactorization

namespace Langlands.BaseChange

open GeneralLinear Unramified ValuativeRel CyclicPrincipalSeriesRowFactorization
open Conductor.UnramifiedPrincipalSeries (principalSeries IsResidueCardinality)
open CyclicRankOneSegmentHead (HasSurjectionEmbedding)

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

/-- For regular permuted tuples, the image of a nonzero principal series map is
the normalized induction of any nonzero row representations through which the
row principal series admit quotient and embedding maps. -/
def CyclicPrincipalSeriesRowFactorizationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) {m d r : ℕ}
    {ϖ : F.Carrierˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier) ϖ)
    {q : ℕ} (hq : IsResidueCardinality (F := F.Carrier) q)
    (h : m + 1 = r * (d + 1)) (z : Fin (m + 1) → ℂˣ) (_hz : Function.Injective z)
    (w : Equiv.Perm (Fin (m + 1)))
    (J : Fin r → SmoothRep.{0, u, v} ℂ (GeneralLinear (d + 1) F.Carrier))
    (_hJ : ∀ i, Nontrivial (J i))
    (_hrow : ∀ i, HasSurjectionEmbedding
      (principalSeries hϖ d hq (rowTuple h z i)) (J i).representation
      (principalSeries hϖ d hq (rowTuple h (z ∘ w) i)))
    (A : (principalSeries hϖ m hq z).IntertwiningMap (principalSeries hϖ m hq (z ∘ w)))
    (_hA : A ≠ 0),
    Nonempty (A.range.toRepresentation.Equiv
      (F.canonicalTopologicalData.normalizedProductInduced (rowShape h)
        (fun i => (J i).representation)))

theorem cyclicPrincipalSeriesRowFactorization : CyclicPrincipalSeriesRowFactorizationStatement.{u, v} := by
  intro p hp F m d r ϖ hϖ q hq h z hz w J hJ hrow A hA
  obtain ⟨Q, I, hQ, hI, he⟩ := exists_row_factorization F hϖ hq h z hz w J hJ hrow A hA
  exact nonempty_image_equiv_of_factorization A Q I hQ hI he

end Langlands.BaseChange
