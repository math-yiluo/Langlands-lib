import Langlands.BaseChange.Unitary.PrincipalSeriesBruhatJacquet
import Langlands.Representation.Jacquet.PositiveOrbit
import Langlands.Representation.Geometric.OrbitRestriction

/-! # The Jacquet filtration with support conditions -/

noncomputable section

open CategoryTheory
open scoped NNReal

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

open Langlands.Group.RelativeWeyl

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] (B : BorelData G)

/-- The projection of a principal series onto its unnormalized Jacquet module. -/
abbrev principalClass (χ : B.UnramifiedCharacter) :
    B.principalSeries χ →ₗ[ℂ] B.jacquet (B.principalSeries χ) :=
  Jacquet.Localization.mk (B.principalSeries χ).representation B.borel.U 1

/-- The filtration of `jacquetStatement_of_bruhat`, retaining its description by supports. -/
theorem exists_bruhatSupportFiltration [T2Space G] [SigmaCompactSpace G]
    [CompactSpace (Induction.LeftQuotient B.borel.P)] [Finite B.W]
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hproj : Continuous B.decomposition.projection)
    (rep : B.W → normalizer B.borel.M) (hrep : ∀ w, (QuotientGroup.mk (rep w) : B.W) = w)
    (hbij : Function.Bijective fun w =>
      DoubleCoset.mk B.borel.P B.borel.P ((rep w : G))⁻¹)
    (hx : ∀ w, ∀ h ∈ B.borel.U, ((rep w : G))⁻¹ * h * rep w ∈ B.borel.P →
      ((rep w : G))⁻¹ * h * rep w ∈ B.borel.U)
    (hmod : ∀ w l, (B.borel.modulus l : ℝ≥0) * B.borel.modulus (B.leviConj (rep w) l) =
      (B.cellModulus (rep w) l : ℝ≥0) ^ 2) :
    ∀ χ : B.UnramifiedCharacter, ∃ (m : ℕ) (e : Fin m ≃ B.W)
      (s : Geometric.OrderedDoubleCosets B.borel.P B.borel.P m)
      (C : ObjectRepFiltration (B.jacquet (B.principalSeries χ)) m),
      (∀ i, s.representative i = (rep (e i) : G)) ∧
      (∀ i, Nonempty ((C.gradedRepresentation i).ρ.Equiv
        (Langlands.characterRepresentation (B.borel.halfModulus * χ.weylCharacter (e i))))) ∧
      ∀ k v, v ∈ C.subrepresentation k ↔ ∃ f : B.principalSeries χ,
        (∀ g, B.eval χ f g ≠ 0 → Induction.quotientMap B.borel.P g ∈ s.initialOrbits k) ∧
        B.principalClass χ f = v := by
  classical
  intro χ
  have : Finite (DoubleCoset.Quotient (B.borel.P : Set G) (B.borel.P : Set G)) :=
    Finite.of_surjective _ hbij.2
  obtain ⟨m, ⟨s₀⟩⟩ := Geometric.closedSubgroupOrbitOrdering G B.borel.P B.borel.P
    B.borel.closed_P B.borel.closed_P inferInstance
  obtain ⟨e, s, hs⟩ := s₀.classifiedRepresentatives (fun w => (rep w : G)) hbij
  let τ : SmoothRep.{0, u, 0} ℂ B.borel.M := χ.smoothCharacter.toSmoothRep
  let I := Aubert.General.normalizedInductionFunctor.{u, 0} B.decomposition B.borel.closed_U
  let J := Aubert.General.jacquetFunctor.{u, u} B.decomposition B.borel.closed_U
  let F := Aubert.General.jacquetSupportFiltration.{u, 0} B.decomposition B.borel.closed_U
    B.decomposition B.borel.closed_U s
  let Fl := F.twist B.halfCharacter
  let C := CuspidalSupport.objectFiltrationAt Fl τ
  let eI : B.principalSeries χ ≅ I.obj τ :=
    B.trivialRadical.normalizedInductionIso B.decomposition rfl
      (Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups B.borel.U
        B.borel.closed_U hlim) τ
  let Φ : (((I ⋙ J ⋙ SmoothRep.toRep) ⋙ B.halfCharacter.twistFunctor).obj τ).ρ.Equiv
      (B.jacquet (B.principalSeries χ)).ρ :=
    (Representation.equivOfIso (B.halfCharacter.twistFunctor.mapIso
      (SmoothRep.toRep.mapIso (J.mapIso eI.symm)))).trans (B.jacquetTwistEquiv _)
  refine ⟨m, e, s, LengthTwo.transport Φ C, hs, fun i => ⟨?_⟩, ?_⟩
  · refine (C.equivTransportGradedEquiv Φ i).symm.trans ?_
    rw [← hrep (e i)]
    exact ((Representation.equivOfIso ((F.twistGradedIso B.halfCharacter i).app τ ≪≫
      B.halfCharacter.twistFunctor.mapIso (B.jacquetOrbitIso hlim hproj s i (rep (e i)) (hs i)
        τ))).trans (twistEquiv B.borel.halfModulus
          (B.orbitGradedEquiv hlim hproj (rep (e i)) (hx (e i)) (hmod (e i)) τ))).trans
      (B.weightEquiv χ (rep (e i)))
  · intro k v
    change Φ.symm v ∈ C.subrepresentation k ↔ _
    constructor
    · rintro ⟨g, hg, he⟩
      refine ⟨eI.inv.hom g, hg, ?_⟩
      apply Φ.symm.toLinearEquiv.injective
      exact he
    · rintro ⟨f, hf, rfl⟩
      exact ⟨eI.hom.hom f, hf, rfl⟩

/-- Nonnegative evaluations on the radical orbit, positive at the representative, prevent
moving the support into the previous initial union modulo Jacquet relations. -/
theorem principalClass_ne_of_positive (χ : B.UnramifiedCharacter)
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    {m : ℕ} (s : Geometric.OrderedDoubleCosets B.borel.P B.borel.P m) (i : Fin m)
    (f g : B.principalSeries χ)
    (hpos : 0 < (B.eval χ f (s.representative i)⁻¹).re)
    (hnonneg : ∀ u : B.borel.U, 0 ≤ (B.eval χ f ((s.representative i)⁻¹ * u)).re)
    (hg : ∀ x, B.eval χ g x ≠ 0 →
      Induction.quotientMap B.borel.P x ∈ s.initialOrbits i.castSucc) :
    B.principalClass χ f ≠ B.principalClass χ g := by
  let x := (s.representative i)⁻¹
  have hz (u : B.borel.U) : B.eval χ g (x * u) = 0 := by
    by_contra hu
    have ho : Induction.quotientMap B.borel.P (x * u) ∈
        Geometric.cosetOrbit B.borel.P B.borel.P (s.representative i) :=
      ⟨⟨u, B.borel.U_le_P u.2⟩, rfl⟩
    rw [← s.initialOrbits_succ_diff] at ho
    exact ho.2 (hg _ hu)
  let ℓ : B.principalSeries χ →ₗ[ℂ] ℂ :=
    { toFun := fun v => B.eval χ v x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  intro heq
  have hrel := (Jacquet.Localization.mk_eq_iff _ _ 1 f g).mp heq
  rw [Jacquet.Localization.relations_one] at hrel
  apply Jacquet.mk_ne_zero_of_re_nonneg_on_orbit (B.principalSeries χ).representation
    (B.principalSeries χ).isSmooth B.borel.U hlim (f - g) ℓ _ _
    ((Representation.Coinvariants.mk_eq_zero _).mpr hrel)
  · change 0 < (B.eval χ f x - B.eval χ g x).re
    have h := hz 1
    rw [Subgroup.coe_one, mul_one] at h
    rw [h, sub_zero]
    exact hpos
  · intro u
    change 0 ≤ (B.eval χ f (x * u) - B.eval χ g (x * u)).re
    rw [hz, sub_zero]
    exact hnonneg u

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData
