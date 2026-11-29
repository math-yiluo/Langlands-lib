import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierCharacterSymmetry
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SchwartzCharacterSymmetry
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardModularNormalizationProof
import Langlands.Representation.Plancherel.CompactNormalizedInductionDuality
import Langlands.Representation.Plancherel.RationalNormKernelTopology
import Langlands.Representation.Aubert.General.CharacterTwistEquivalences
import Langlands.Representation.Aubert.General.InductionCarrierTransport
import Langlands.Representation.Exponents.UnramifiedTwistRadicals

/-! # The induced Schwartz character comparisons of VIII.2.2

The three comparisons of `SemistandardInducedCharacterSymmetryStatement` are proved from
equivalences between actual normalized inductions and the general symmetries of the character
`θ_π(f) = trace π(f)`:

* the smooth contragredient of `i_P^G(A)` is equivalent to `i_P^G(B)` when `A^∨ ≅ B`, by the
  compact-picture duality `CompactInduction.integralDualEquiv`;
* the conjugate representation of `i_P^G(A)` is equivalent to `i_P^G(B)` when `Ā ≅ B`: a smooth
  induced function is the same function with values in the conjugate space, and the half modulus
  `δ_P^{1/2}` is real;
* the twist of `i_P^G(A)` by a unitary unramified character `χ` of `G` is equivalent to
  `i_P^G(B)` when `χ|_M ⊗ A ≅ B`, since `χ` is trivial on the unipotent radical.
-/

noncomputable section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

universe u uV uG uW

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ComplexConjugate
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.Induction

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (P : Subgroup G)

/-- A smooth induced function, regarded on the conjugate space of the induced representation,
is the same function with values in the conjugate space of the inducing representation. -/
def conjSmoothInducedEquiv (σ : Representation ℂ P V) :
    (ConjSpace.rep (smoothInduced P σ)).Equiv (smoothInduced P (ConjSpace.rep σ)) where
  toFun F := ⟨⟨fun x => ConjSpace.equiv V (eval P σ ((ConjSpace.equiv _).symm F) x),
      fun q x => ((ConjSpace.equiv _).symm F).1.2 q x⟩, by
    obtain ⟨K, hK⟩ := ((ConjSpace.equiv _).symm F).2
    exact ⟨K, fun k => Subtype.ext (funext fun x =>
      congrArg (fun φ : EquivariantFunctions P σ => φ.1 x) (hK k))⟩⟩
  invFun F := ConjSpace.equiv _ ⟨⟨fun x => (ConjSpace.equiv V).symm
      (eval P (ConjSpace.rep σ) F x), fun q x => F.1.2 q x⟩, by
    obtain ⟨K, hK⟩ := F.2
    exact ⟨K, fun k => Subtype.ext (funext fun x =>
      congrArg (fun φ : EquivariantFunctions P (ConjSpace.rep σ) => φ.1 x) (hK k))⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  isIntertwining' _ := rfl

@[simp]
theorem conjSmoothInducedEquiv_eval (σ : Representation ℂ P V)
    (F : ConjSpace (SmoothFunctions P σ)) (x : G) :
    eval P (ConjSpace.rep σ) (conjSmoothInducedEquiv P σ F) x =
      ConjSpace.equiv V (eval P σ ((ConjSpace.equiv _).symm F) x) :=
  rfl

end Langlands.Induction

namespace Langlands.Aubert.General

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P M U : Subgroup G}
  (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))

/-- An equivalence `Ā ≅ B` of Levi representations gives an equivalence between the conjugate
of the inducing representation `p ↦ δ_P(p)^{1/2} A(m(p))` and the inducing representation of
`B`, because the half modulus is real. -/
def conjInducingEquiv {A : SmoothRep.{0, uG, uV} ℂ M} {B : SmoothRep.{0, uG, uW} ℂ M}
    (e : (ConjSpace.rep A.representation).Equiv B.representation) :
    (ConjSpace.rep (inducingRepresentation h hU A)).Equiv (inducingRepresentation h hU B) :=
  Representation.Equiv.mk e.toLinearEquiv fun q => LinearMap.ext fun v => by
    have hreal :
        conj ((HaarModulus.closedHalfCharacter U hU P h.le_normalizer q : ℂˣ) : ℂ) =
          ((HaarModulus.closedHalfCharacter U hU P h.le_normalizer q : ℂˣ) : ℂ) := by
      simp only [HaarModulus.closedHalfCharacter, Jacquet.complexCharacter_apply,
        Complex.conj_ofReal]
    change e.toLinearEquiv (ConjSpace.equiv A
        (((HaarModulus.closedHalfCharacter U hU P h.le_normalizer q : ℂˣ) : ℂ) •
          A.representation (h.projection q) ((ConjSpace.equiv A).symm v))) =
      ((HaarModulus.closedHalfCharacter U hU P h.le_normalizer q : ℂˣ) : ℂ) •
        B.representation (h.projection q) (e.toLinearEquiv v)
    rw [map_smulₛₗ, hreal, map_smul]
    exact congrArg _ (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap
      (h.projection q) v)

/-- An equivalence `Ā ≅ B` of Levi representations gives an equivalence between the conjugate
of the normalized induction of `A` and the normalized induction of `B`. -/
def conjNormalizedInductionEquiv {A : SmoothRep.{0, uG, uV} ℂ M}
    {B : SmoothRep.{0, uG, uW} ℂ M}
    (e : (ConjSpace.rep A.representation).Equiv B.representation) :
    (ConjSpace.rep ((normalizedInductionFunctor.{uG, uV} h hU).obj A).representation).Equiv
      ((normalizedInductionFunctor.{uG, uW} h hU).obj B).representation :=
  (Induction.conjSmoothInducedEquiv P (inducingRepresentation h hU A)).trans
    (Induction.smoothInducedEquiv P (conjInducingEquiv h hU e))

end Langlands.Aubert.General

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

attribute [local instance] fourierCharacterCompactOpen fourierCharacterParabolicLC

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  {nu : cocharacterLattice S} (hnu : IsGenericCocharacter i nu)
  {K : OpenSubgroup (rationalPoints G)} (hKc : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i nu ∅) (K : Subgroup (rationalPoints G)))
  {N : ℕ} [Nonempty (Fin N)] (rho : MatrixRepresentation G (Fin N))

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  [∀ t, IsAffine (T t).X.left]
  (a : ∀ t, (T t).toGrp ⟶ (chosenLeviModel t).scheme)
  (ha : ∀ t, IsSplitComponent (a t))
  [∀ t, ((chosenLeviModel t).splitCenter (a t)).Normal]
  [∀ t, MeasurableSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  (muM : ∀ t, Measure (levi t ⧸ (chosenLeviModel t).splitCenter (a t)))
  [∀ t, (muM t).IsHaarMeasure] [∀ t, (muM t).IsInvInvariant]
  (d : ∀ t : SemistandardSpectralIndex i, CompactData t)
  {muG : Measure (rationalPoints G)} [muG.IsMulLeftInvariant]
  (hsw : SquareIntegrableWeight muG (rationalXi hKc hPK) (rationalHeight (F := F) rho))

set_option hygiene false in
local notation "Rep(" p ")" => IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)
set_option hygiene false in
local notation "DS(" p "," A ")" => IsSquareIntegrableModCentralSubgroup
  ((chosenLeviModel p).splitCenter (a p))
  ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) (A).obj.representation (muM p)

variable (hT : ∀ (p : SemistandardSpectralIndex i) (A : Rep(p)), DS(p,A) →
  HasTemperedCoefficients (rationalXi hKc hPK) (rationalHeight (F := F) rho)
    ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj A.obj).representation)

set_option hygiene false in
local notation "λg" => Space.translate (rationalTranslationWeights K.isOpen hKc hPK rho) 1
set_option hygiene false in
local notation "checkC" =>
  Space.check (rationalXi_inv hG hi hnu K.isOpen hKc hPK) (rationalHeight_inv rho)

include hG hsw in
/-- A left invariant measure satisfying Lemma II.1.5 for the actual `Ξ` and `σ` is right
invariant: it is finite on compact sets, and the rational points of the connected reductive
group `G` are unimodular. -/
theorem isMulRightInvariant_of_squareIntegrableWeight : muG.IsMulRightInvariant := by
  have : IsFiniteMeasureOnCompacts muG :=
    (rationalL2Weights K.isOpen hKc hPK rho hsw).isFiniteMeasureOnCompacts
      (continuous_rationalXi K.isOpen hKc hPK) (continuous_rationalHeight rho)
  exact isMulRightInvariant_of_modularCharacter_eq_one muG (ambient_modularCharacter hG)

include hG hsw in
/-- A left invariant measure satisfying Lemma II.1.5 for the actual `Ξ` and `σ` is invariant
under inversion. -/
theorem isInvInvariant_of_squareIntegrableWeight : muG.IsInvInvariant := by
  have : IsFiniteMeasureOnCompacts muG :=
    (rationalL2Weights K.isOpen hKc hPK rho hsw).isFiniteMeasureOnCompacts
      (continuous_rationalXi K.isOpen hKc hPK) (continuous_rationalHeight rho)
  exact isInvInvariant_of_modularCharacter_eq_one muG (ambient_modularCharacter hG)

omit [∀ t, IsAffine (T t).X.left] [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, (muM t).IsInvInvariant] in
/-- The check-character comparison of VIII.2.2. -/
theorem semistandardInducedCharacterCheck :
    SemistandardInducedCharacterCheckStatement hG hi hnu hKc hPK rho a ha muM d hsw hT := by
  intro p A B hsqA hsqB ⟨e₀⟩ f g
  have : muG.IsMulRightInvariant := isMulRightInvariant_of_squareIntegrableWeight hG hKc hPK rho hsw
  have : muG.IsInvInvariant := isInvInvariant_of_squareIntegrableWeight hG hKc hPK rho hsw
  let E : (smoothContragredient
      ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
        A.obj).representation).Equiv
      ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
        B.obj).representation :=
    (CompactInduction.integralDualEquiv (decomposition p) (isClosed_radical p)
      (isClosed_parabolic p) (d p).projection_continuous (d p).compact (d p).isCompact
      (d p).factorization_mem (ambient_modularCharacter hG)
      (rationalSemistandardModularNormalization hG hi p) A.obj hsqA.1).trans
      (normalizedInductionEquivOfEquiv (decomposition p) (isClosed_radical p) e₀)
  let ht := rationalTranslationWeights K.isOpen hKc hPK rho
  have h₁ : λg g⁻¹ (checkC f) = Space.translate ht g⁻¹ g⁻¹ (checkC (λg g f)) :=
    Space.ext fun x => by
      change f ((g⁻¹⁻¹ * x * 1)⁻¹) = f (g⁻¹ * (g⁻¹⁻¹ * x * g⁻¹)⁻¹ * 1)
      congr 1
      group
  change schwartzCharacter _ _ _ (λg g⁻¹ (checkC f)) = schwartzCharacter _ _ _ (λg g f)
  rw [h₁]
  refine (schwartzCharacter_translate_conj _ ht _ _ g⁻¹ _).trans ?_
  exact (schwartzCharacter_smoothContragredient _ E _ _ _ _ fun x => rfl).symm

omit [∀ t, IsAffine (T t).X.left] [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, (muM t).IsInvInvariant] in
/-- The conjugate-character comparison of VIII.2.2. -/
theorem semistandardInducedCharacterConj :
    SemistandardInducedCharacterConjStatement hG hi hnu hKc hPK rho a ha muM d hsw hT := by
  intro p A B hsqA hsqB ⟨e₀⟩ f g
  let E := conjNormalizedInductionEquiv (decomposition p) (isClosed_radical p) e₀
  change conj (schwartzCharacter _ _ _ (λg g (checkC f))) =
    schwartzCharacter _ _ _ (λg g (checkC (Space.complexConj f)))
  refine (schwartzCharacter_conj _ E _ _ _ _ fun x => ?_).symm
  change f ((g⁻¹ * x * 1)⁻¹) = conj (Space.complexConj f ((g⁻¹ * x * 1)⁻¹))
  rw [Space.complexConj_apply, Complex.conj_conj]

omit [∀ t, IsAffine (T t).X.left] [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, (muM t).IsInvInvariant] in
/-- The twist-character comparison of VIII.2.2. -/
theorem semistandardInducedCharacterTwist :
    SemistandardInducedCharacterTwistStatement hG hi hnu hKc hPK rho a ha muM d hsw hT := by
  intro χ p A B hsqA hsqB ⟨e₀⟩ f g
  have hker : IsOpen (χ.val.toMonoidHom.ker : Set (rationalPoints G)) :=
    Subgroup.isOpen_mono (fun x hx => rationalUnitaryUnramified_eq_one_of_mem χ.2 hx)
      (Plancherel.isOpen_rationalCommonNormKernel G)
  let χs : Induction.SmoothCharacter ℂ (rationalPoints G) := ⟨χ.val.toMonoidHom, hker⟩
  have hU : radical p ≤ χs.toMonoidHom.ker := by
    obtain ⟨P, M, U, j, l, r, _, _, _, _, _, hr, hrj, _⟩ := p.isParabolicWithLeviAndRadical
    intro x hx
    have hx' : x ∈ (SubgroupFunctor.range (r ≫ j)).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
      rw [hrj]
      exact hx
    obtain ⟨y, rfl⟩ := hx'
    exact rationalUnitaryUnramified_eq_one_of_mem χ.2
      (RepresentedParabolic.map_mem_rationalCommonNormKernel_of_isUnipotent (r ≫ j)
        hr.2.2.2.1 y)
  let E : (Langlands.twist χ.val.toMonoidHom
      ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
        A.obj).representation).Equiv
      ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
        B.obj).representation :=
    (normalizedInductionCharacterTwistEquiv (decomposition p) (isClosed_radical p) χs hU
      A.obj).trans (normalizedInductionEquivOfEquiv (decomposition p) (isClosed_radical p) e₀)
  change (χ.val g : ℂ) * schwartzCharacter _ _ _ (λg g (checkC f)) =
    schwartzCharacter _ _ _ (λg g (checkC (rationalSchwartzUnitaryTwist hG hKc hPK rho χ f)))
  refine Eq.trans ?_ (schwartzCharacter_twist _ χ.val.toMonoidHom hker E
    (CompactInduction.induced_isAdmissible (decomposition p) (isClosed_radical p)
      (d p).compact (d p).isCompact (d p).factorization_mem A.obj (d p).projection_continuous
      hsqA.1)
    (hT p A hsqA) _ _ (f' := (χ.val g : ℂ) • λg g (checkC f)) fun x => ?_).symm
  · exact ((schwartzCharacter _ _ _).map_smul (χ.val g : ℂ) _).symm
  have hχ' : χ.val ((g⁻¹ * x * 1)⁻¹) * χ.val x = χ.val g := by
    rw [mul_one, mul_inv_rev, inv_inv, map_mul, map_inv, mul_comm, ← mul_assoc,
      mul_inv_cancel, one_mul]
  have hχ : (χ.val (g⁻¹ * x * 1)⁻¹ : ℂ) * (χ.val x : ℂ) = (χ.val g : ℂ) := by
    rw [← Units.val_mul, hχ']
  change (χ.val g : ℂ) * f ((g⁻¹ * x * 1)⁻¹) =
    rationalSchwartzUnitaryTwist hG hKc hPK rho χ f ((g⁻¹ * x * 1)⁻¹) * (χ.val x : ℂ)
  rw [rationalSchwartzUnitaryTwist_apply, mul_assoc (f _), hχ, mul_comm]

omit [∀ t, IsAffine (T t).X.left] [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, (muM t).IsInvInvariant] in
/-- **The induced character comparisons of VIII.2.2** for the actual normalized inductions of
irreducible admissible square-integrable Levi representations. -/
theorem semistandardInducedCharacterSymmetry :
    SemistandardInducedCharacterSymmetryStatement hG hi hnu hKc hPK rho a ha muM d hsw hT :=
  ⟨semistandardInducedCharacterCheck hG hi hnu hKc hPK rho a ha muM d hsw hT,
    semistandardInducedCharacterConj hG hi hnu hKc hPK rho a ha muM d hsw hT,
    semistandardInducedCharacterTwist hG hi hnu hKc hPK rho a ha muM d hsw hT⟩

end Langlands.HarishChandraSchwartz.RationalSemistandard
