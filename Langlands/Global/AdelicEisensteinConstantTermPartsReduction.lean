import Langlands.Global.AdelicEisensteinConstantTermPartsPremises
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicAutomorphicExponentDecompositionProof
import Langlands.Global.AdelicParameterTwistAutomorphy
import Langlands.Global.CuspidalTestExpansion.FullPiece
import Langlands.Global.CuspidalTestExpansion.PieceProperties
import Langlands.Global.AdelicTwistedConvolution
import Langlands.Global.AdelicImaginaryIntertwiningProperties
import Langlands.Global.AdelicStandardNestedLeviParabolic
import Langlands.Analysis.Meromorphic.CoordinateGluing
import Langlands.Global.AdelicSplitComponentShifts
import Langlands.Global.AdelicStandardBruhatConstantTerm

/-! # Reduction of the splitting of constant terms of Eisenstein series to its steps

`EisensteinConstantTermPartsStatement` splits the constant term `E(λ)_Q` of a continued Eisenstein
family at an imaginary parameter `λ` into a main part `M_Q(λ)`, a combination of continued relative
Eisenstein series, and a remainder `ℰ_Q(λ)`, and bounds the exponents of their constant terms along
every standard `R ⊆ Q` (Lapid 2011, (12), (13), Lemma 6 and Corollary 2, pp.322–323).

This module states `EisensteinConstantTermPartsReductionStatement`: the target follows from
`RelativeEisensteinImaginaryContinuationStatement` and the six statements of
`Langlands.Global.AdelicEisensteinConstantTermPartsPremises`. The theorem
`eisensteinConstantTermPartsReduction` proves it, using the Library theorems
`constantTermAutomorphy` and `automorphicExponentDecomposition`.

The helper `EisensteinConstantTermPartsReduction.exists_relativeContinuation` turns the
continuation of one presentation of `P_S ⊆ P_SQ` into the form required by the target (all
presentations, and the twist itself when `P_S = P_SQ`);
`EisensteinConstantTermPartsReduction.exists_common_budget` combines the budgets and sets of real
parts obtained for the finitely many pairs `(Q, R)`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces Langlands.Aubert.General.RationalPointFamily
  StandardParabolicFamily

attribute [local instance] relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit
  relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

namespace EisensteinConstantTermPartsReduction

section Presentation

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {L J : StandardIndex F G fam.i fam.ν}

/-- The relative series of a presentation `t` of `P_L` inside `P_J` depend on `t` only through
the morphism `P_L → G`, which is `fam.p L` for every presentation. -/
theorem relativeSeries_congr (t t' : NestedLeviParabolic fam L J)
    (f : AdelicGroupPoints F G → ℂ) :
    (t.HasSummableRelativeSeries f ↔ t'.HasSummableRelativeSeries f) ∧
      t.relativeEisensteinSeries f = t'.relativeEisensteinSeries f := by
  have key : ∀ x y : fam.P L ⟶ G, x = y →
      ((∀ g, Summable (fun c : RelativeRationalCosets F x (fam.p J) =>
          f (((c.out : rationalImage F (fam.p J)) : AdelicGroupPoints F G) * g))) ↔
        (∀ g, Summable (fun c : RelativeRationalCosets F y (fam.p J) =>
          f (((c.out : rationalImage F (fam.p J)) : AdelicGroupPoints F G) * g)))) ∧
      (fun g => ∑' c : RelativeRationalCosets F x (fam.p J),
          f (((c.out : rationalImage F (fam.p J)) : AdelicGroupPoints F G) * g)) =
        (fun g => ∑' c : RelativeRationalCosets F y (fam.p J),
          f (((c.out : rationalImage F (fam.p J)) : AdelicGroupPoints F G) * g)) := by
    rintro x y rfl
    exact ⟨Iff.rfl, rfl⟩
  exact key _ _ (t.inclusion_comp.trans t'.inclusion_comp.symm)

/-- For a presentation of `P_L` inside `P_J = P_L`, the relative series of a twist `φ_μ` of a
function on `U_L(𝔸) M_L(F) \ G(𝔸)` is summable and equals `φ_μ`. -/
theorem twist_relativeSeries_of_eq [IsClosedImmersion (fam.p L).hom.hom.left]
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p L) K)
    {φ : AdelicGroupPoints F G → ℂ}
    (hφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p L) (fam.iU L) (fam.l L)) φ)
    (t : NestedLeviParabolic fam L J) (hJL : J = L) (mu : ComplexCharacterParameter F (fam.P L)) :
    t.HasSummableRelativeSeries (hK.parameterTwist φ mu) ∧
      hK.parameterTwist φ mu = t.relativeEisensteinSeries (hK.parameterTwist φ mu) := by
  have hrat : IsLeftInvariantUnder F G (rationalImage F (t.inclusion ≫ fam.p J))
      (hK.parameterTwist φ mu) := by
    rw [t.inclusion_comp]
    exact (fam.parameterTwist_isLeftInvariant hK hφ mu).2
  have hle : rationalImage F (fam.p J) ≤ rationalImage F (t.inclusion ≫ fam.p J) := by
    apply rationalImage_le_of_range_le
    rw [t.inclusion_comp, hJL]
  have : Subsingleton t.RelativeCosets :=
    ⟨fun a b => by
      induction a using Quotient.inductionOn with
      | _ x =>
      induction b using Quotient.inductionOn with
      | _ z =>
      apply Quotient.sound
      show QuotientGroup.rightRel _ x z
      rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf]
      exact hle (Subgroup.mul_mem _ z.2 (Subgroup.inv_mem _ x.2))⟩
  refine ⟨fun g => Summable.of_finite, ?_⟩
  funext g
  exact (fam.fullPiece_series t hJL _ hrat g).symm

end Presentation

section Continuation

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "root[" sfam "," L "]" =>
  (⟨⟨(sfam).T, (sfam).i, (sfam).ν, (L).val, (sfam).f L⟩, (sfam).isCompatible L⟩ :
    ParabolicRootPresentation ((sfam).p L) ((sfam).l L) ((sfam).a L))

/-- The continued relative Eisenstein series of `RelativeEisensteinImaginaryContinuationStatement`,
for every presentation, and equal to the twist itself when `P_L = P_J`. -/
theorem exists_relativeContinuation (hrel : RelativeEisensteinImaginaryContinuationStatement)
    (L J : StandardIndex F G fam.i fam.ν) (hLJ : L ≤ J)
    (K : Subgroup (AdelicGroupPoints F G)) (hKL : IsIwasawaCompact (fam.p L) K)
    (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
    (hKmax : IsMaximalCompactSubgroup F G K)
    (hKlevi : ∀ L', IsMaximalCompactSubgroup F (fam.M L')
      (K.comap (map F (fam.M L') G (fam.l L' ≫ fam.p L')).toMonoidHom))
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hrho : IsClosedSubgroup rho)
    (ψ : AdelicGroupPoints F G → ℂ)
    (hψ : IsSquareIntegrableInducedForm K hKL.isCompact rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) (fam.p L) (fam.iU L) (fam.l L) ψ) :
    ∃ (E : ComplexCharacterParameter F (fam.P L) → AdelicGroupPoints F G → ℂ)
      (D : Set (ComplexCharacterParameter F (fam.P L))),
      Set.range (imaginaryParameter F (fam.P L)) ⊆ D ∧
      (∀ g, IsMeromorphicInCoordinatesOn (fun mu => E mu g) D) ∧
      (∃ R : ℝ, ∀ mu : ComplexCharacterParameter F (fam.P L),
        (root[fam.intrinsicStandardFamily J, fam.intrinsicStandardIndex J L hLJ]).IsRegularParameter
            ((fam.intrinsicStandardFamily J).isCompatible
              (fam.intrinsicStandardIndex J L hLJ)).splitComponent.1.isSplitSubtorus.1
            fam.maximalSplit.isSplitSubtorus.1 R (fam.intrinsicNestedParameterEquiv hLJ mu) →
          ∀ np : NestedLeviParabolic fam L J,
            np.HasSummableRelativeSeries (hKL.parameterTwist ψ mu) ∧
            E mu = np.relativeEisensteinSeries (hKL.parameterTwist ψ mu)) ∧
      (∀ x : RealCharacterParameter F (fam.P L),
        fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J
          (E (imaginaryParameter F (fam.P L) x))) ∧
      (J = L → ∀ x : RealCharacterParameter F (fam.P L),
        E (imaginaryParameter F (fam.P L) x) =
          hKL.parameterTwist ψ (imaginaryParameter F (fam.P L) x)) := by
  obtain ⟨t⟩ := standardNestedLeviParabolic fam L J hLJ
  obtain ⟨E, D, hDim, hEmer, ⟨R, hER⟩, hEaut⟩ :=
    hrel F G fam L J hLJ t K hKL hKmin hKmax hKlevi rho hsmooth hrho ψ hψ
  by_cases hJL : J = L
  · subst hJL
    have : FiniteDimensional ℂ (ComplexCharacterParameter F (fam.P J)) := (hEmer 1).1
    let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
    refine ⟨fun mu => hKL.parameterTwist ψ mu, Set.univ, Set.subset_univ _, fun g => ?_,
      ⟨0, fun mu _ np => twist_relativeSeries_of_eq hKL hψ.1.1 np rfl mu⟩, fun x => ?_,
      fun _ x => rfl⟩
    · exact isMeromorphicInCoordinatesOn_univ (fun n e =>
        (differentiable_const (ψ g)).mul (hKL.differentiable_heightPower e.toLinearMap g))
    · have hidx : fam.indexOfSimpleRoots ∅ = ⟨∅, Set.empty_subset _⟩ :=
        Subtype.ext (by simp [StandardParabolicFamily.indexOfSimpleRoots])
      have hKe : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K := hidx ▸ hKmin
      exact parameterTwistAutomorphy F G fam J K hKL hKmax hKe hKlevi rho hsmooth hrho ψ hψ.1
        (imaginaryParameter F (fam.P J) x)
  · refine ⟨E, D, hDim, hEmer, ⟨R, fun mu hmu np => ?_⟩, hEaut, fun h => absurd h hJL⟩
    have h := hER mu hmu
    have hc := relativeSeries_congr t np (hKL.parameterTwist ψ mu)
    exact ⟨hc.1.mp h.1, h.2.trans hc.2⟩

end Continuation

/-- Finitely many budgets and finite sets of forms, each with a monotone property, have a common
budget and common finite sets. -/
theorem exists_common_budget {Idx X : Type*} [DecidableEq X] (s : Finset Idx) (good : X → Prop)
    (z : X) (P : Idx → ℕ → Finset X → Finset X → Prop)
    (hmono : ∀ i kb kb' A A' B B', kb ≤ kb' → A ⊆ A' → B ⊆ B' → P i kb A B → P i kb' A' B')
    (h : ∀ i ∈ s, ∃ kb A B, (∀ a ∈ A ∪ B, good a) ∧ z ∉ B ∧ P i kb A B) :
    ∃ kb A B, (∀ a ∈ A ∪ B, good a) ∧ z ∉ B ∧ ∀ i ∈ s, P i kb A B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, ∅, ∅, by simp, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨kb, A, B, hg, hz, hP⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨kb', A', B', hg', hz', hP'⟩ := h j (Finset.mem_insert_self j s)
    refine ⟨kb + kb', A ∪ A', B ∪ B', fun a ha => ?_, ?_, fun i hi => ?_⟩
    · simp only [Finset.mem_union] at ha
      rcases ha with (ha | ha) | (ha | ha)
      · exact hg a (Finset.mem_union_left _ ha)
      · exact hg' a (Finset.mem_union_left _ ha)
      · exact hg a (Finset.mem_union_right _ ha)
      · exact hg' a (Finset.mem_union_right _ ha)
    · simp only [Finset.mem_union, not_or]
      exact ⟨hz, hz'⟩
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hmono _ _ _ _ _ _ _ (Nat.le_add_left _ _) Finset.subset_union_right
          Finset.subset_union_right hP'
      · exact hmono _ _ _ _ _ _ _ (Nat.le_add_right _ _) Finset.subset_union_left
          Finset.subset_union_left (hP i hi)

/-- A real function on a finite type is bounded by a natural number. -/
theorem exists_nat_bound {X : Type*} [Fintype X] (u : X → ℝ) : ∃ C : ℕ, ∀ j, u j ≤ C :=
  ⟨∑ j, ⌈u j⌉₊, fun j => (Nat.le_ceil _).trans (by
    exact_mod_cast Finset.single_le_sum (f := fun j => ⌈u j⌉₊) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j))⟩

end EisensteinConstantTermPartsReduction

/-- **Reduction of the splitting of constant terms of Eisenstein series.**
`EisensteinConstantTermPartsStatement` (Lapid 2011, (12), (13), Lemma 6 and Corollary 2) follows
from the continuation of relative Eisenstein series on the imaginary axis
(`RelativeEisensteinImaginaryContinuationStatement`) and the six steps stated in
`Langlands.Global.AdelicEisensteinConstantTermPartsPremises`: automorphy of the Eisenstein family
at imaginary parameters, the regular expansion of the constant terms of the main part and of the
remainder with Bruhat labels, the meromorphy of these constant terms, the passage from a regular
expansion to a point of holomorphy, the real parts of Bruhat labels (Lemma 6) and the contraction
property of Bruhat slopes. -/
def EisensteinConstantTermPartsReductionStatement : Prop :=
  RelativeEisensteinImaginaryContinuationStatement →
    EisensteinFamilyImaginaryAutomorphyStatement →
    EisensteinPartsRegularExpansionStatement →
    EisensteinPartsConstantTermMeromorphyStatement →
    PolynomialOrbitRegularContinuationStatement →
    BruhatLabelRealPartStatement →
    BruhatSlopeContractionStatement →
    EisensteinConstantTermPartsStatement

set_option maxHeartbeats 1600000 in
open EisensteinConstantTermPartsReduction in
/-- Proof of `EisensteinConstantTermPartsReductionStatement`. -/
theorem eisensteinConstantTermPartsReduction : EisensteinConstantTermPartsReductionStatement := by
  intro hrel hauto hgen hmer hspec hsign hnorm F _ _ G _ _ T i _ ν hG hi hν 𝓕 idx K hKmax hK hKlevi
    D N d rho hsmooth hcalc hrho π hπ
    J q v b E DE hv hb hE hEreg Ω _ w cw hW hinj hsurj k ψ coeff DM hψ hcoeff hexp
    Kinf Δ0 wpar IsReduced
  let _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  -- the compact `K` serves the minimal parabolic
  let S0 : ArthurTruncation.StandardIndex hG hi ν := ⟨∅, Finset.empty_mem_powerset _⟩
  have h0 : 𝓕.indexOfSimpleRoots ∅ = ⟨∅, Set.empty_subset _⟩ :=
    Subtype.ext (by simp [StandardParabolicFamily.indexOfSimpleRoots])
  have hKmin : IsIwasawaCompact (𝓕.p (𝓕.indexOfSimpleRoots ∅)) K := by
    have h : 𝓕.indexOfSimpleRoots ∅ = idx S0 := h0.trans (Subtype.ext Finset.coe_empty.symm)
    rw [h]
    exact hK S0
  have hKe : IsIwasawaCompact (𝓕.p ⟨∅, Set.empty_subset _⟩) K := h0 ▸ hKmin
  -- standard indices
  have hle : ∀ (SQ : Finset (characterLattice T)) (S : ArthurTruncation.StandardIndex hG hi ν),
      S.1 ⊆ SQ → idx S ≤ 𝓕.finsetIndex SQ := by
    intro SQ S h α hα
    exact ⟨h hα, (idx S).2 hα⟩
  have hfull : ∀ S : ArthurTruncation.StandardIndex hG hi ν, 𝓕.finsetIndex S.1 = idx S :=
    fun S => Subtype.ext (Set.inter_eq_left.mpr (idx S).2)
  -- the continued relative Eisenstein series
  have hErelEx := fun (SQ : Finset (characterLattice T)) (S : ArthurTruncation.StandardIndex hG hi ν)
      (t : Ω S) (a : Fin k) (hLJ : idx S ≤ 𝓕.finsetIndex SQ) =>
    exists_relativeContinuation 𝓕 hrel (idx S) (𝓕.finsetIndex SQ) hLJ K (hK S) hKmin hKmax
      hKlevi rho hsmooth hrho (ψ S t a) (hψ S t a)
  choose Erel' DR' hErel' using hErelEx
  obtain ⟨Erel, hErel⟩ : ∃ Erel : Finset (characterLattice T) →
      ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω S → Fin k →
        ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots) →
          AdelicGroupPoints F G → ℂ,
      ∀ SQ S t a (h : idx S ≤ 𝓕.finsetIndex SQ), Erel SQ S t a = Erel' SQ S t a h :=
    ⟨fun SQ S t a => if h : idx S ≤ 𝓕.finsetIndex SQ then Erel' SQ S t a h else fun _ _ => 0,
      fun SQ S t a h => dite_eq_left h⟩
  obtain ⟨DR, hDR⟩ : ∃ DR : Finset (characterLattice T) →
      ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω S → Fin k →
        Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots)),
      ∀ SQ S t a (h : idx S ≤ 𝓕.finsetIndex SQ), DR SQ S t a = DR' SQ S t a h :=
    ⟨fun SQ S t a => if h : idx S ≤ 𝓕.finsetIndex SQ then DR' SQ S t a h else ∅,
      fun SQ S t a h => dite_eq_left h⟩
  have hc2 : ∀ (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) (a : Fin k)
      (x : RealCharacterParameter F (Standard.parabolicScheme i ν S.roots)),
      Erel S.1 S t a (imaginaryParameter F _ x) =
        (hK S).parameterTwist (ψ S t a) (imaginaryParameter F _ x) := by
    intro S t a x
    have hLJ := hle S.1 S subset_rfl
    rw [hErel S.1 S t a hLJ]
    exact (hErel' S.1 S t a hLJ).2.2.2.2 (hfull S) x
  obtain ⟨bruhat⟩ : Nonempty (∀ R : StandardIndex F G i ν,
      StandardBruhatConstantTermData 𝓕 (idx J) R) :=
    ⟨fun R => (𝓕.nonempty_standardBruhatConstantTermData (idx J) R).some⟩
  have hgen' := hgen F G T i ν hG hi hν K hKmax hK hKlevi D rho hsmooth hcalc hrho π hπ J q v b E
    DE hv hb hE hEreg Ω w cw hW hinj hsurj k ψ coeff DM hψ hcoeff hexp Erel DR (by
      intro SQ S t a hLJ
      obtain ⟨h1, h2, h3, h4, -⟩ := hErel' SQ S t a hLJ
      rw [hErel SQ S t a hLJ, hDR SQ S t a hLJ]
      exact ⟨h1, h2, h3, h4⟩) bruhat
  have hmer' := hmer F G T i ν hG hi hν K hKmax hK hKlevi D rho hsmooth hcalc hrho π hπ J q v b E
    DE hv hb hE hEreg Ω w cw hW hinj hsurj k ψ coeff DM hψ hcoeff hexp Erel DR (by
      intro SQ S t a hLJ
      obtain ⟨h1, h2, h3, h4, -⟩ := hErel' SQ S t a hLJ
      rw [hErel SQ S t a hLJ, hDR SQ S t a hLJ]
      exact ⟨h1, h2, h3, h4⟩)
  obtain ⟨m, e0, he0⟩ := hnorm F G T i ν hG hi hν
  -- automorphy
  have hautE : ∀ x : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots),
      imaginaryParameter F _ x ∈ DE →
        𝓕.IsAutomorphicOn hsmooth Kinf rho 𝓕.top (E (imaginaryParameter F _ x)) :=
    fun x hx => hauto F G T i ν hG hi hν K hKmax hK hKlevi D rho hsmooth hcalc hrho J q v b E DE
      hv hb hE hEreg x hx
  have hautM : ∀ (x : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots))
      (SQ : Finset (characterLattice T)),
      𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ)
        (∑ S : ArthurTruncation.StandardIndex hG hi ν,
          ∑ t ∈ Finset.univ.filter (fun t : Ω S => S.1 ⊆ SQ ∧ IsReduced SQ S t),
            ∑ a, coeff S t a (imaginaryParameter F _ x) •
              Erel SQ S t a (wpar S t (imaginaryParameter F _ x))) := by
    intro x SQ
    show _ ∈ 𝓕.automorphicSubmodule hsmooth Kinf rho (𝓕.finsetIndex SQ)
    refine Submodule.sum_mem _ fun S _ => Submodule.sum_mem _ fun t ht =>
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
    have hLJ := hle SQ S (Finset.mem_filter.mp ht).2.1
    show 𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) _
    rw [hErel SQ S t a hLJ]
    simp only [wpar]
    rw [weylParameter_imaginaryParameter]
    exact (hErel' SQ S t a hLJ).2.2.2.1 _
  have hautQ : ∀ x : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots),
      imaginaryParameter F _ x ∈ DE → ∀ SQ : Finset (characterLattice T),
      𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ)
        (𝓕.constantTerm (𝓕.finsetIndex SQ) (E (imaginaryParameter F _ x))) :=
    fun x hx SQ => constantTermAutomorphy F G 𝓕 Kinf rho hsmooth hrho 𝓕.top (𝓕.finsetIndex SQ)
      (𝓕.le_top _) _ (hautE x hx)
  have hautQE : ∀ x : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots),
      imaginaryParameter F _ x ∈ DE → ∀ SQ : Finset (characterLattice T),
      𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ)
        (𝓕.constantTerm (𝓕.finsetIndex SQ) (E (imaginaryParameter F _ x)) -
          ∑ S : ArthurTruncation.StandardIndex hG hi ν,
            ∑ t ∈ Finset.univ.filter (fun t : Ω S => S.1 ⊆ SQ ∧ IsReduced SQ S t),
              ∑ a, coeff S t a (imaginaryParameter F _ x) •
                Erel SQ S t a (wpar S t (imaginaryParameter F _ x))) :=
    fun x hx SQ => Submodule.sub_mem (𝓕.automorphicSubmodule hsmooth Kinf rho (𝓕.finsetIndex SQ))
      (hautQ x hx SQ) (hautM x SQ)
  -- the exponent clauses for one pair `(Q, R)`, with a budget and sets of real parts
  let PP : Finset (characterLattice T) × StandardIndex F G i ν → ℕ →
      Finset (V T →ₗ[ℝ] ℝ) → Finset (V T →ₗ[ℝ] ℝ) → Prop := fun p kb AM AE =>
    p.2 ≤ 𝓕.finsetIndex p.1 →
    ∀ x : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots),
      imaginaryParameter F _ x ∈ DE ∩ DM →
      letI := 𝓕.affineP p.2
      letI := 𝓕.finiteTypeP p.2
      (∃ (n : ℕ) (nu : Fin n → ComplexCharacterParameter F (𝓕.P p.2)) (deg : Fin n → ℕ)
          (f : Fin n → AdelicGroupPoints F G → ℂ),
        ∑ j, (deg j + 1) ≤ kb ∧
        (∀ j, 𝓕.HasPolynomialOrbit p.2 (nu j) (deg j) (f j)) ∧
        𝓕.constantTerm p.2 (∑ S : ArthurTruncation.StandardIndex hG hi ν,
          ∑ t ∈ Finset.univ.filter (fun t : Ω S => S.1 ⊆ p.1 ∧ IsReduced p.1 S t),
            ∑ a, coeff S t a (imaginaryParameter F _ x) •
              Erel p.1 S t a (wpar S t (imaginaryParameter F _ x))) = ∑ j, f j ∧
        ∀ j, (∃ a ∈ AM, (∀ X : V T, pair T (restrictToTorus F i ν p.2.1
              (parameterRealPart F (Standard.parabolicScheme i ν p.2.1)
                (nu j - halfModulusParameter F (𝓕.P p.2)))) X = a X) ∧
            ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D p.2 (nu j)
              (halfModulusParameter F (𝓕.P p.2)) X).re = a X) ∧
          ‖e0 (parameterRestrict (torusToParabolic F i ν p.2.1)
              (nu j - halfModulusParameter F (𝓕.P p.2)))‖ ≤
            ‖e0 (parameterRestrict (torusToParabolic F i ν J.roots)
              (imaginaryParameter F _ x))‖ + kb) ∧
      (∃ (n : ℕ) (nu : Fin n → ComplexCharacterParameter F (𝓕.P p.2)) (deg : Fin n → ℕ)
          (f : Fin n → AdelicGroupPoints F G → ℂ),
        ∑ j, (deg j + 1) ≤ kb ∧
        (∀ j, 𝓕.HasPolynomialOrbit p.2 (nu j) (deg j) (f j)) ∧
        𝓕.constantTerm p.2 (𝓕.constantTerm (𝓕.finsetIndex p.1) (E (imaginaryParameter F _ x)) -
          ∑ S : ArthurTruncation.StandardIndex hG hi ν,
            ∑ t ∈ Finset.univ.filter (fun t : Ω S => S.1 ⊆ p.1 ∧ IsReduced p.1 S t),
              ∑ a, coeff S t a (imaginaryParameter F _ x) •
                Erel p.1 S t a (wpar S t (imaginaryParameter F _ x))) = ∑ j, f j ∧
        ∀ j, (∃ a ∈ AE, (∀ X : V T, pair T (restrictToTorus F i ν p.2.1
              (parameterRealPart F (Standard.parabolicScheme i ν p.2.1)
                (nu j - halfModulusParameter F (𝓕.P p.2)))) X = a X) ∧
            ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D p.2 (nu j)
              (halfModulusParameter F (𝓕.P p.2)) X).re = a X) ∧
          ‖e0 (parameterRestrict (torusToParabolic F i ν p.2.1)
              (nu j - halfModulusParameter F (𝓕.P p.2)))‖ ≤
            ‖e0 (parameterRestrict (torusToParabolic F i ν J.roots)
              (imaginaryParameter F _ x))‖ + kb ∧
          ∃ (s : (bruhat p.2).Index) (l : Fin q)
            (es : Finset (ComplexCharacterParameter F (𝓕.P ((bruhat p.2).sourceIndex s))))
            (ec : ComplexCharacterParameter F (𝓕.P ((bruhat p.2).sourceIndex s)) →
              AdelicGroupPoints F G → ℂ),
            (∃ β ∈ J.roots, schemeWeylCharacterAction 𝓕.i s.val β ∉
              AddSubgroup.closure (p.1 : Set (characterLattice T))) ∧
            𝓕.IsAutomorphicExponentDecomposition hsmooth Kinf rho ((bruhat p.2).sourceIndex s)
              (𝓕.constantTerm ((bruhat p.2).sourceIndex s) (v l)) es ec ∧
            ∃ mu ∈ es, ec mu ≠ 0 ∧
              nu j = ((bruhat p.2).piece s).exponentSlope ((bruhat p.2).targetIndex_le s)
                  ((bruhat p.2).targetLeviRetraction s) (imaginaryParameter F _ x) +
                ((bruhat p.2).piece s).exponentOffset ((bruhat p.2).targetIndex_le s)
                  ((bruhat p.2).targetLeviRetraction s)
                  (mu + halfModulusParameter F (𝓕.P ((bruhat p.2).sourceIndex s))))
  have hmono : ∀ p kb kb' AM AM' AE AE', kb ≤ kb' → AM ⊆ AM' → AE ⊆ AE' →
      PP p kb AM AE → PP p kb' AM' AE' := by
    intro p kb kb' AM AM' AE AE' hkb hAM hAE hP hS x hx
    obtain ⟨⟨n, nu, deg, f, h1, h2, h3, h4⟩, ⟨n', nu', deg', f', h1', h2', h3', h4'⟩⟩ :=
      hP hS x hx
    have hkb' : (kb : ℝ) ≤ kb' := Nat.cast_le.mpr hkb
    refine ⟨⟨n, nu, deg, f, h1.trans hkb, h2, h3, fun j => ⟨?_, (h4 j).2.trans (by linarith)⟩⟩,
      ⟨n', nu', deg', f', h1'.trans hkb, h2', h3', fun j =>
        ⟨?_, (h4' j).2.1.trans (by linarith), (h4' j).2.2⟩⟩⟩
    · obtain ⟨a, ha, h⟩ := (h4 j).1
      exact ⟨a, hAM ha, h⟩
    · obtain ⟨a, ha, h⟩ := (h4' j).1
      exact ⟨a, hAE ha, h⟩
  -- one pair `(Q, R)`
  have hpair : ∀ SQ ∈ Δ0.powerset, ∀ S : StandardIndex F G i ν, S ≤ 𝓕.finsetIndex SQ →
      ∃ (kb : ℕ) (AM AE : Finset (V T →ₗ[ℝ] ℝ)), (∀ a ∈ AM ∪ AE, ∃ y : characterLattice T → ℝ,
        (∀ α, y α ≤ 0) ∧ a = ∑ α ∈ Δ0, y α • eval T α) ∧ (0 : V T →ₗ[ℝ] ℝ) ∉ AE ∧
        PP (SQ, S) kb AM AE := by
    intro SQ hSQ S hS
    have hSsub : S.1 ⊆ (SQ : Set (characterLattice T)) := fun α hα => (hS hα).1
    obtain ⟨R₀, n, ⟨mM, LM, cM, hlabM, hregM⟩, ⟨mE, LE, cE, hlabE, hregE⟩⟩ := hgen' SQ hSQ S hS
    obtain ⟨D', hD', hmerD'⟩ := hmer' SQ hSQ S hS
    have hlabM' :
        letI := 𝓕.affineP S
        letI := 𝓕.finiteTypeP S
        ∀ kk : Fin mM, ∃ a : V T →ₗ[ℝ] ℝ,
        (∃ y : characterLattice T → ℝ, (∀ α, y α ≤ 0) ∧ a = ∑ α ∈ Δ0, y α • eval T α) ∧
        (∀ x : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots),
          (∀ X : V T, pair T (restrictToTorus F i ν S.1
              (parameterRealPart F (Standard.parabolicScheme i ν S.1)
                (LM kk (imaginaryParameter F _ x) + cM kk -
                  halfModulusParameter F (𝓕.P S)))) X = a X) ∧
            ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S
              (LM kk (imaginaryParameter F _ x) + cM kk)
              (halfModulusParameter F (𝓕.P S)) X).re = a X) ∧
        ∀ lam, ‖e0 (parameterRestrict (torusToParabolic F i ν S.1) (LM kk lam))‖ ≤
          ‖e0 (parameterRestrict (torusToParabolic F i ν J.roots) lam)‖ := by
      intro kk
      obtain ⟨s, l, es, ec, -, hdec, mu, hmu, hne, hL, hc⟩ := hlabM kk
      obtain ⟨a, hsg, -, hre⟩ := hsign F G T i ν hG hi hν K hKmax hK hKlevi D rho hsmooth hcalc
        hrho J (v l) (hv l) S (bruhat S) s es ec hdec mu hmu hne
      refine ⟨a, hsg, fun x => ?_, fun lam => ?_⟩
      · rw [hL, hc]
        exact hre x
      · rw [hL]
        exact he0 (idx J) S (bruhat S) s lam
    have hlabE' :
        letI := 𝓕.affineP S
        letI := 𝓕.finiteTypeP S
        ∀ kk : Fin mE, ∃ a : V T →ₗ[ℝ] ℝ,
        ((∃ y : characterLattice T → ℝ, (∀ α, y α ≤ 0) ∧ a = ∑ α ∈ Δ0, y α • eval T α) ∧
          a ≠ 0) ∧
        (∀ x : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots),
          (∀ X : V T, pair T (restrictToTorus F i ν S.1
              (parameterRealPart F (Standard.parabolicScheme i ν S.1)
                (LE kk (imaginaryParameter F _ x) + cE kk -
                  halfModulusParameter F (𝓕.P S)))) X = a X) ∧
            ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S
              (LE kk (imaginaryParameter F _ x) + cE kk)
              (halfModulusParameter F (𝓕.P S)) X).re = a X) ∧
        ∀ lam, ‖e0 (parameterRestrict (torusToParabolic F i ν S.1) (LE kk lam))‖ ≤
          ‖e0 (parameterRestrict (torusToParabolic F i ν J.roots) lam)‖ := by
      intro kk
      obtain ⟨s, l, es, ec, hiff, hdec, mu, hmu, hne, hL, hc⟩ := hlabE kk
      obtain ⟨a, hsg, ha0, hre⟩ := hsign F G T i ν hG hi hν K hKmax hK hKlevi D rho hsmooth hcalc
        hrho J (v l) (hv l) S (bruhat S) s es ec hdec mu hmu hne
      refine ⟨a, ⟨hsg, fun h0 => hiff.mp fun β hβ =>
        AddSubgroup.closure_mono hSsub (ha0 h0 β hβ)⟩, fun x => ?_, fun lam => ?_⟩
      · rw [hL, hc]
        exact hre x
      · rw [hL]
        exact he0 (idx J) S (bruhat S) s lam
    choose aM haM using hlabM'
    choose aE haE using hlabE'
    obtain ⟨CM, hCM⟩ := exists_nat_bound (fun kk : Fin mM =>
      letI := 𝓕.affineP S
      letI := 𝓕.finiteTypeP S
      ‖e0 (parameterRestrict (torusToParabolic F i ν S.1)
        (cM kk - halfModulusParameter F (𝓕.P S)))‖)
    obtain ⟨CE, hCE⟩ := exists_nat_bound (fun kk : Fin mE =>
      letI := 𝓕.affineP S
      letI := 𝓕.finiteTypeP S
      ‖e0 (parameterRestrict (torusToParabolic F i ν S.1)
        (cE kk - halfModulusParameter F (𝓕.P S)))‖)
    obtain ⟨kb, hkbM, hkbE, hkbCM, hkbCE⟩ : ∃ kb : ℕ, mM * (n + 1) ≤ kb ∧ mE * (n + 1) ≤ kb ∧
        CM ≤ kb ∧ CE ≤ kb := by
      generalize mM * (n + 1) = A
      generalize mE * (n + 1) = B
      exact ⟨A + B + CM + CE, by omega, by omega, by omega, by omega⟩
    have hCMk : (CM : ℝ) ≤ kb := by exact_mod_cast hkbCM
    have hCEk : (CE : ℝ) ≤ kb := by exact_mod_cast hkbCE
    refine ⟨kb, Finset.univ.image aM, Finset.univ.image aE, ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨kk, -, rfl⟩ := Finset.mem_image.mp ha
        exact (haM kk).1
      · obtain ⟨kk, -, rfl⟩ := Finset.mem_image.mp ha
        exact (haE kk).1.1
    · intro h0
      obtain ⟨kk, -, hkk⟩ := Finset.mem_image.mp h0
      exact (haE kk).1.2 hkk
    · intro _ x hx
      try dsimp only
      have hct := constantTermAutomorphy F G 𝓕 Kinf rho hsmooth hrho (𝓕.finsetIndex SQ) S hS _
        (hautM x SQ)
      obtain ⟨es, h, hsum, hh⟩ := automorphicExponentDecomposition F G 𝓕 K hKmax hKe hKlevi rho
        hsmooth hrho S _ hct
      obtain ⟨r, nu, deg, f, hdeg, horb, heq, hnu⟩ := hspec F G T i ν hG hi hν D J S _ D' mM n LM
        cM R₀ (imaginaryParameter F _ x) (fun g => (hmerD' g).1) (hD' x hx) hregM es h hsum
        (fun κ hκ => (hh κ hκ).2.1)
      have hctE := constantTermAutomorphy F G 𝓕 Kinf rho hsmooth hrho (𝓕.finsetIndex SQ) S hS _
        (hautQE x hx.1 SQ)
      obtain ⟨esE, hE', hsumE, hhE⟩ := automorphicExponentDecomposition F G 𝓕 K hKmax hKe hKlevi
        rho hsmooth hrho S _ hctE
      obtain ⟨rE, nuE, degE, fE, hdegE, horbE, heqE, hnuE⟩ := hspec F G T i ν hG hi hν D J S _ D'
        mE n LE cE R₀ (imaginaryParameter F _ x) (fun g => (hmerD' g).2) (hD' x hx) hregE esE hE'
        hsumE (fun κ hκ => (hhE κ hκ).2.1)
      refine ⟨⟨r, nu, deg, f, hdeg.trans hkbM, horb, heq, fun j => ?_⟩,
        ⟨rE, nuE, degE, fE, hdegE.trans hkbE, horbE, heqE, fun j => ?_⟩⟩
      · obtain ⟨kk, hkk⟩ := hnu j
        refine ⟨⟨aM kk, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
        · rw [hkk]
          exact (haM kk).2.1 x
        · have h1 := (haM kk).2.2 (imaginaryParameter F _ x)
          have h2 := hCM kk
          have e1 :
              letI := 𝓕.affineP S
              letI := 𝓕.finiteTypeP S
              e0 (parameterRestrict (torusToParabolic F i ν S.1)
                  (nu j - halfModulusParameter F (𝓕.P S))) =
                e0 (parameterRestrict (torusToParabolic F i ν S.1)
                    (LM kk (imaginaryParameter F _ x))) +
                  e0 (parameterRestrict (torusToParabolic F i ν S.1)
                    (cM kk - halfModulusParameter F (𝓕.P S))) := by
            rw [hkk, add_sub_assoc]
            exact (congrArg e0 (map_add (parameterRestrict (torusToParabolic F i ν S.1)) _ _)).trans
              (map_add e0 _ _)
          refine (le_of_eq (congrArg norm e1)).trans ((norm_add_le _ _).trans ?_)
          linarith
      · obtain ⟨kk, hkk⟩ := hnuE j
        obtain ⟨s, l, es', ec', hiff, hdec, mu, hmu, hne, hL, hc⟩ := hlabE kk
        have hex : ∃ β ∈ J.roots, schemeWeylCharacterAction 𝓕.i s.val β ∉
            AddSubgroup.closure (SQ : Set (characterLattice T)) := by
          by_contra hcon
          simp only [not_exists, not_and, not_not] at hcon
          exact hiff.mp hcon
        refine ⟨⟨aE kk, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_,
          s, l, es', ec', hex, hdec, mu, hmu, hne, ?_⟩
        · rw [hkk]
          exact (haE kk).2.1 x
        · have h1 := (haE kk).2.2 (imaginaryParameter F _ x)
          have h2 := hCE kk
          have e1 :
              letI := 𝓕.affineP S
              letI := 𝓕.finiteTypeP S
              e0 (parameterRestrict (torusToParabolic F i ν S.1)
                  (nuE j - halfModulusParameter F (𝓕.P S))) =
                e0 (parameterRestrict (torusToParabolic F i ν S.1)
                    (LE kk (imaginaryParameter F _ x))) +
                  e0 (parameterRestrict (torusToParabolic F i ν S.1)
                    (cE kk - halfModulusParameter F (𝓕.P S))) := by
            rw [hkk, add_sub_assoc]
            exact (congrArg e0 (map_add (parameterRestrict (torusToParabolic F i ν S.1)) _ _)).trans
              (map_add e0 _ _)
          refine (le_of_eq (congrArg norm e1)).trans ((norm_add_le _ _).trans ?_)
          linarith
        · rw [hkk, hL, hc]
          rfl
  -- all pairs together
  have : Finite (StandardIndex F G i ν) :=
    (𝓕.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots 𝓕.i 𝓕.ν).finite_subsets.to_subtype
  let : Fintype (StandardIndex F G i ν) := Fintype.ofFinite _
  obtain ⟨kb, AM, AE, hgood, hz, hP⟩ := exists_common_budget
    (Δ0.powerset ×ˢ (Finset.univ : Finset (StandardIndex F G i ν)))
    (fun a : V T →ₗ[ℝ] ℝ => ∃ y : characterLattice T → ℝ, (∀ α, y α ≤ 0) ∧
      a = ∑ α ∈ Δ0, y α • eval T α) 0 PP hmono (by
      rintro ⟨SQ, S⟩ hp
      obtain ⟨hSQ, -⟩ := Finset.mem_product.mp hp
      by_cases hS : S ≤ 𝓕.finsetIndex SQ
      · exact hpair SQ hSQ S hS
      · exact ⟨0, ∅, ∅, by simp, by simp, fun h => absurd h hS⟩)
  refine ⟨kb, AM, AE, hgood, hz, m, e0, bruhat, Erel, DR, ?_, hc2, fun x hx =>
    ⟨hautE x hx.1, fun SQ hSQ => ⟨hautM x SQ, hautQE x hx.1 SQ, fun S hS =>
      hP (SQ, S) (Finset.mem_product.mpr ⟨hSQ, Finset.mem_univ _⟩) hS x hx⟩⟩⟩
  intro SQ S t a hLJ
  obtain ⟨h1, h2, h3, h4, -⟩ := hErel' SQ S t a hLJ
  rw [hErel SQ S t a hLJ, hDR SQ S t a hLJ]
  exact ⟨h1, h2, h3, h4⟩

end Langlands.Global
