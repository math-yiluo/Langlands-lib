import Langlands.Endoscopy.Weighted.StandardLocalTransfer
import Langlands.Endoscopy.Weighted.ToralIntegralProof
import Langlands.Endoscopy.Weighted.OrdinaryKernelProof

/-! # The unweighted ordinary Lie identity at the full Levi subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory MulAction ActionOrbital Nonstandard QuotientIntegration

universe i x y g r u v w a b d

/-- The tower with a single node and no proper induced parameter. -/
def StableTower.single : StableTower.{0,0} Unit where
  dim _ := 0
  proper _ := Empty
  child _ s := s.elim
  decrease _ s := s.elim
  index _ s := s.elim
  nonzero _ s := s.elim

instance (j : Unit) : IsEmpty (StableTower.single.proper j) :=
  inferInstanceAs (IsEmpty Empty)

theorem StableTower.single_stable (J : Unit → ℂ) (j : Unit) :
    StableTower.single.stable J j = J j :=
  StableTower.single.stable_leaf J j

/-- A relative space reduced to zero gives weight one to every nonempty family. -/
theorem pairedProjectedWeight_eq_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {W : Submodule ℝ V} (hW : W = ⊥) {I : Type*} [Finite I]
    [Nonempty I] (y : I → V) : pairedProjectedWeight W y = 1 := by
  subst hW
  let : MeasurableSpace (⊥ : Submodule ℝ V) := borel _
  have : BorelSpace (⊥ : Submodule ℝ V) := ⟨rfl⟩
  have hs : convexHull ℝ (Set.range fun i => (⊥ : Submodule ℝ V).orthogonalProjectionOnto (y i)) =
      Set.univ :=
    Subsingleton.eq_univ_of_nonempty (Set.range_nonempty _).convexHull
  have hp := (stdOrthonormalBasis ℝ (⊥ : Submodule ℝ V)).volume_parallelepiped
  rw [Subsingleton.eq_univ_of_nonempty
    ⟨0, (mem_parallelepiped_iff _ 0).2 ⟨0, Set.left_mem_Icc.2 zero_le_one, by simp⟩⟩] at hp
  show volume.real _ = 1
  rw [hs, Measure.real, hp, ENNReal.toReal_one]

section Unweighted

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The class sum with every Arthur weight replaced by one: the
discriminant-normalized sum of ordinary orbital integrals of the unit. -/
def LieSumData.unweightedValue (P : LieSumData F) (m : P.Measures) (w : P.C → ℂ) : ℂ :=
  letI := Fintype.ofFinite P.C
  ∑ c, w c * ((lieDiscriminantFactor F (P.point c) : ℂ) *
    orbitalIntegral P.G (P.point c) (m.ν c) (unitTest P.U))

/-- If all Arthur weights are one, the weighted class sum is unweighted. -/
theorem LieSumData.value_eq_unweightedValue (P : LieSumData F) (m : P.Measures) (w : P.C → ℂ)
    (h : ∀ c q, arthurWeight P.μ (P.Y c q) = 1) : P.value m w = P.unweightedValue m w := by
  unfold LieSumData.value lieClassSum LieSumData.unweightedValue weightedLieIntegral
    arthurIntegral orbitalIntegral
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp [arthurIntegrand, h c q]

variable {Γ : Type g} [Group Γ] [Finite Γ] {D : BasedDatum.{i,x,y}} {H : BasedDatum.{a,b,d}}
  {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {η : Γ →* H.datum.Aut}
  {S M : Set D.I} {T : Set H.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- At the full Levi subgroup the relative space is zero, so every Arthur
weight of the family is one. -/
theorem LocalLieFamily.weight_univ {e : V ≃ₗ[ℝ] RealCocharacters D}
    {C : LocalLevi π σ Set.univ} (U : LocalLieFamily C e) (c : RegularParameter π σ Set.univ)
    (k : (U.family.data c).C) (q : LeftQuotient (stabilizer (U.family.data c).G
      ((U.family.data c).point k))) :
    arthurWeight (U.family.data c).μ ((U.family.data c).Y k q) = 1 := by
  refine Quotient.inductionOn q fun h => ?_
  rw [U.weight c k h]
  exact pairedProjectedWeight_eq_one (Submodule.inf_orthogonal_eq_bot _) _

/-- At the full Levi subgroup the family takes unweighted values. -/
theorem LocalLieFamily.value_univ {e : V ≃ₗ[ℝ] RealCocharacters D}
    {C : LocalLevi π σ Set.univ} (U : LocalLieFamily C e) (c : RegularParameter π σ Set.univ)
    (w : (U.family.data c).C → ℂ) :
    U.family.value c w = (U.family.data c).unweightedValue (U.family.measures c) w :=
  LieSumData.value_eq_unweightedValue _ _ _ (U.weight_univ c)

/-- The diagram of the unweighted identity: a single endoscopic node, with
no proper induced parameter, both indices equal to one. -/
def StandardDiagram.unweighted (σ : Γ →* D.datum.Aut) (M : Set D.I)
    (R : ParameterRestriction ρ η S T) : StandardDiagram ρ σ S M Unit Unit where
  H _ := H
  η _ := η
  T _ := T
  restrict _ := R
  tower := StableTower.single
  node := id
  leviIndex := 1
  ambientIndex _ := 1
  levi_ne := one_ne_zero
  ambient_ne _ := one_ne_zero

/-- For the unweighted diagram the standard identity compares the ordinary
class sum with the trivial-character class sum of the endoscopic node. -/
theorem StandardDiagram.Realization.unweighted_equation_iff {R : ParameterRestriction ρ η S T}
    (X : (StandardDiagram.unweighted σ M R).Realization π) (c : RegularParameter π ρ S) :
    X.Equation c ↔ X.weighted c = (X.induced ()).value (R.map c) (fun _ => 1) := by
  unfold StandardDiagram.Realization.Equation StandardDiagram.Realization.stable
  simp [StandardDiagram.unweighted, StableTower.single_stable,
    StandardDiagram.Realization.trivial]

end Unweighted

section Laurent

attribute [local instance] LocalField.Laurent.valuativeRel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Γ : Type g} [Group Γ] [Finite Γ] {D : BasedDatum.{i,x,y}} {H : BasedDatum.{i,x,y}}
  {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {η : Γ →* H.datum.Aut}
  {S M : Set D.I} {T : Set H.I} {N : ℕ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Transfer of the unweighted identity from the Laurent series field of the
residue field to `F`, at every regular parameter. -/
theorem StandardDiagram.LocalData.unweighted_of_laurent {R : ParameterRestriction ρ η S T}
    {e : V ≃ₗ[ℝ] RealCocharacters D} {es : Unit → V ≃ₗ[ℝ] RealCocharacters H} {χ : D.Y → ℂ}
    {X : (StandardDiagram.unweighted σ M R).LocalData π e es χ}
    {Y : (StandardDiagram.unweighted σ M R).LocalData (ComparisonFields.laurent π).other e es χ}
    (hw : WeightedFacetIndependenceStatement.{i,x,y,g,u,u,u,w})
    (hX : X.Good) (hY : Y.Good)
    (hg : WaldspurgerGood N (ringChar (LocalField.ResidueField F)))
    (hr : Module.finrank ℤ D.X ≤ N)
    (hy : ∀ c : IntegralRegularParameter (ComparisonFields.laurent π).other ρ S,
      Y.U.family.value (Y.image c.val) (Y.character c.val) =
        (Y.Ui ()).family.value (R.map c.val) (fun _ => 1))
    (c : RegularParameter π ρ S) :
    X.U.family.value (X.image c) (X.character c) =
      (X.Ui ()).family.value (R.map c) (fun _ => 1) :=
  (StandardDiagram.Realization.unweighted_equation_iff X.realization c).mp
    (StandardDiagram.LocalData.of_laurent hw GeometricLie.ordinaryKernel
      ToralIntegral.toralIntegralStatement hX hY hg hr
      (fun c => (StandardDiagram.Realization.unweighted_equation_iff Y.realization c.val).mpr
        (hy c)) c)

/-- At the full Levi subgroups of the ambient and endoscopic data the
transferred identity is between unweighted sums of orbital integrals. -/
theorem StandardDiagram.LocalData.unweighted_of_laurent_univ
    {R : ParameterRestriction ρ η S Set.univ}
    {e : V ≃ₗ[ℝ] RealCocharacters D} {es : Unit → V ≃ₗ[ℝ] RealCocharacters H} {χ : D.Y → ℂ}
    {X : (StandardDiagram.unweighted σ Set.univ R).LocalData π e es χ}
    {Y : (StandardDiagram.unweighted σ Set.univ R).LocalData (ComparisonFields.laurent π).other
      e es χ}
    (hw : WeightedFacetIndependenceStatement.{i,x,y,g,u,u,u,w})
    (hX : X.Good) (hY : Y.Good)
    (hg : WaldspurgerGood N (ringChar (LocalField.ResidueField F)))
    (hr : Module.finrank ℤ D.X ≤ N)
    (hy : ∀ c : IntegralRegularParameter (ComparisonFields.laurent π).other ρ S,
      (Y.U.family.data (Y.image c.val)).unweightedValue (Y.U.family.measures (Y.image c.val))
          (Y.character c.val) =
        ((Y.Ui ()).family.data (R.map c.val)).unweightedValue
          ((Y.Ui ()).family.measures (R.map c.val)) (fun _ => 1))
    (c : RegularParameter π ρ S) :
    (X.U.family.data (X.image c)).unweightedValue (X.U.family.measures (X.image c))
        (X.character c) =
      ((X.Ui ()).family.data (R.map c)).unweightedValue ((X.Ui ()).family.measures (R.map c))
        (fun _ => 1) := by
  have hc := StandardDiagram.LocalData.unweighted_of_laurent hw hX hY hg hr (fun c =>
    ((Y.U.value_univ (Y.image c.val) (Y.character c.val)).trans (hy c)).trans
      ((Y.Ui ()).value_univ (R.map c.val) (fun _ => 1)).symm) c
  exact ((X.U.value_univ (X.image c) (X.character c)).symm.trans hc).trans
    ((X.Ui ()).value_univ (R.map c) (fun _ => 1))

end Laurent

end Langlands.Endoscopy.Weighted
