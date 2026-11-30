import Langlands.Global.AdelicProperBruhatConeShift
import Langlands.Global.AdelicBruhatCellInvariance
import Langlands.Global.AdelicAutomorphicConstantTermStatements
import Langlands.Global.CuspidalTestExpansion.PieceIntegralExpansion

/-! # Proper Bruhat translation equations from inducing exponent signs -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj BigOperators

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open GroupScheme AdelicGroupPoints AdelicSiegelFactors Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic Langlands.Group.RelativeWeylIndexing
  Langlands.Aubert.General.RationalPointFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (b : fam.StandardBruhatConstantTermData I J)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "Param[" S "]" => ComplexCharacterParameter F (fam.P S)
local notation "Fun" => AdelicGroupPoints F G → ℂ
local notation "Root" => SimpleRoot fam.i fam.ν
local notation "Δc" => ComplementarySimpleRoot fam J

set_option maxHeartbeats 2000000 in
private theorem exists_cellOrbits (w : b.Index) (φ : Fun)
    (hf : fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho (b.sourceIndex w)
      (fam.constantTerm (b.sourceIndex w) φ))
    (s : Finset Param[b.sourceIndex w]) (c : Param[b.sourceIndex w] → Fun) (k : ℕ)
    (hsum : fam.constantTerm (b.sourceIndex w) φ = ∑ mu ∈ s, c mu)
    (haut : ∀ mu ∈ s, fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom)
      rho (b.sourceIndex w) (c mu))
    (horbit : ∀ mu ∈ s, fam.HasPolynomialOrbit (b.sourceIndex w)
      (mu + halfModulusParameter F (fam.P (b.sourceIndex w))) k (c mu))
    (lam : Param[I]) (hint : ∀ g, b.IntegrableIntertwining hKmin w φ lam g) :
    ∃ c' : Param[b.sourceIndex w] → Fun, b.intertwiningValue hKmin w φ lam = ∑ mu ∈ s, c' mu ∧
      ∀ mu ∈ s, fam.HasPolynomialOrbit (b.targetIndex w) (b.cellRawExponent w mu lam) k (c' mu) := by
  classical
  let e := Equiv.addRight (halfModulusParameter F (fam.P (b.sourceIndex w)))
  let raw := c ∘ e.symm
  have hs : fam.constantTerm (b.sourceIndex w) φ = ∑ nu ∈ s.map e.toEmbedding, raw nu := by
    simpa only [raw, Finset.sum_map, Function.comp_apply, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply] using hsum
  have hraw (nu : Param[b.sourceIndex w]) (hnu : nu ∈ s.map e.toEmbedding) :
      Continuous (raw nu) ∧
      IsLeftInvariantUnder F G (parabolicUnipotentImage F (fam.p (b.sourceIndex w))
        (fam.iU (b.sourceIndex w))) (raw nu) ∧
      fam.HasPolynomialOrbit (b.sourceIndex w) nu k (raw nu) := by
    obtain ⟨mu, hmu, rfl⟩ := Finset.mem_map.mp hnu
    change Continuous (c (e.symm (e mu))) ∧ _ ∧ _
    simp only [raw, Function.comp_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    exact ⟨(haut mu hmu).2.1.1, fun u hu => (haut mu hmu).1 u (Subgroup.mem_sup_left hu),
      horbit mu hmu⟩
  have hpiece := fam.pieceIntegral_exponentExpansion (b.piece w) (b.sourceIwasawa hKmin w)
    (b.targetLeviRetraction w) (b.targetLeviRetraction_comp w) φ (s.map e.toEmbedding) raw k
    hf.2.1.1 (fun u hu => hf.1 u (Subgroup.mem_sup_left hu)) hs hraw lam hint
  let cs (mu : Param[b.sourceIndex w]) :=
    (b.sourceIwasawa hKmin w).intertwiningIntegral (fam.iU (b.sourceIndex w))
      (fam.iU (b.targetIndex w) ≫ (b.piece w).target.inclusion ≫ fam.p J) (b.lift w).val
      (c mu) (parameterRestrict (b.piece w).source.inclusion lam)
  refine ⟨cs, ?_, fun mu hmu => ?_⟩
  · simpa only [intertwiningValue, Finset.sum_map, Function.comp_apply, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply, raw, cs] using hpiece.1
  · have hm := (hpiece.2 (e mu) (Finset.mem_map.mpr ⟨mu, hmu, rfl⟩)).1
    dsimp only [raw, Function.comp_apply] at hm
    rw [Equiv.symm_apply_apply] at hm
    change fam.HasPolynomialOrbit (b.targetIndex w)
      (weylParameter (fam.l (b.sourceIndex w)) (b.piece w).conjugation
        (b.targetLeviRetraction w) (mu + halfModulusParameter F (fam.P (b.sourceIndex w)) -
          halfModulusParameter F (fam.P (b.sourceIndex w)) +
          parameterRestrict (b.piece w).source.inclusion lam) +
        halfModulusParameter F (fam.P (b.targetIndex w))) k (cs mu) at hm
    rw [add_sub_cancel_right, map_add, add_comm (weylParameter _ _ _ mu)] at hm
    exact hm

variable (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A I).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (j : T₀ ⟶ fam.T)

set_option maxHeartbeats 1500000 in
/-- A meromorphic continuation of the actual proper-source Bruhat sum satisfies cone shift
equations, given the normalized decomposition and the strict source sign criterion. -/
def ProperBruhatInducedShiftStatement [Fintype Root] [Fintype Δc] : Prop :=
  AdelicAutomorphicExponentDecompositionStatement →
  SquareIntegrableConstantTermExponentSignsStatement →
  IsIwasawaCompact (fam.p I) K →
  IsMaximalCompactSubgroup F G K →
  (∀ L, IsMaximalCompactSubgroup F (fam.M L)
    (K.comap (map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
  IsClosedSubgroup rho →
  IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
  ∀ (δ : ℝ), 0 < δ →
  ∀ (φ : Fun), IsSquareIntegrableInducedForm K hKmin.isCompact rho hsmooth
    (adelicDifferentialCommutator_of_smooth F G hsmooth) (fam.p I) (fam.iU I) (fam.l I) φ →
  ∀ (rem : Param[I] → Fun) (D : Set Param[I]),
    Set.range (imaginaryParameter F (fam.P I)) ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => rem lam g) D) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      rem lam = ∑ w : b.ProperSourceIndex, b.summand hKmin w.val φ lam) →
    ∃ ε > 0, ∃ m : ℕ, ∀ x : RealCharacterParameter F (fam.P I),
      HasConeShiftEquations F G fam.T fam.i fam.ν T₀ j J.val δ ε m
        (rem (imaginaryParameter F (fam.P I) x))

set_option maxHeartbeats 3000000 in
theorem properBruhatInducedShift [Fintype Root] [Fintype Δc] :
    b.ProperBruhatInducedShiftStatement hKmin rho hsmooth r hA hT j := by
  classical
  intro hDec hSign hKI hKmax hKLevi hrho hsetup δ hδ φ hφ rem D hD hrem hproper
  have hbot : fam.indexOfSimpleRoots ∅ = fam.bot := Subtype.ext (rootSet_empty fam.i fam.ν)
  have hKbot : IsIwasawaCompact (fam.p fam.bot) K := hbot ▸ hKmin
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  have hSource (w : b.ProperSourceIndex) :
      fam.IsAutomorphicOn hsmooth Kinf rho (b.sourceIndex w.val)
        (fam.constantTerm (b.sourceIndex w.val) φ) :=
    constantTermAutomorphy F G fam Kinf rho hsmooth hrho I (b.sourceIndex w.val)
      (b.sourceIndex_le w.val) φ hφ.1
  have hDecomp (w : b.ProperSourceIndex) := hDec F G fam.connectedReductive K rho hsmooth
    hKmax hrho fam hKbot (b.sourceIndex w.val) (fam.constantTerm (b.sourceIndex w.val) φ) (hSource w)
  choose s c hc using hDecomp
  let nonzero (w : b.ProperSourceIndex) := (s w).filter (fun mu => c w mu ≠ 0)
  have hsubset (w : b.ProperSourceIndex) : nonzero w ⊆ s w := Finset.filter_subset _ _
  have hsum (w : b.ProperSourceIndex) :
      fam.constantTerm (b.sourceIndex w.val) φ = ∑ mu ∈ nonzero w, c w mu := by
    rw [(hc w).sum_eq, Finset.sum_filter_ne_zero]
  have hOrbit (w : b.ProperSourceIndex) (mu : ↥(nonzero w)) :
      ∃ k : ℕ, fam.HasPolynomialOrbit (b.sourceIndex w.val)
        (mu.val + halfModulusParameter F (fam.P (b.sourceIndex w.val))) k (c w mu.val) :=
    (fam.hasExponent_iff (b.sourceIndex w.val) mu.val _).mp
      ((hc w).exponent mu.val (hsubset w mu.property))
  choose deg horbit using hOrbit
  let degree := (Finset.univ : Finset (Σ w : b.ProperSourceIndex, ↥(nonzero w))).sup
    (fun i => deg i.1 i.2)
  let k (w : b.ProperSourceIndex) := Fintype.card ↥(nonzero w)
  let e (w : b.ProperSourceIndex) : Fin (k w) ≃ ↥(nonzero w) := (Fintype.equivFin _).symm
  let mu (w : b.ProperSourceIndex) (i : Fin (k w)) := (e w i).val
  have hneg (w : b.ProperSourceIndex) (i : Fin (k w)) :
      fam.HasNegativeRelativeExponentCoefficients I (b.sourceIndex w.val) (mu w i) := by
    have hm := Finset.mem_filter.mp (e w i).property
    exact hSign F G fam K hKmax hKLevi hKbot rho hsmooth hrho I φ hφ (b.sourceIndex w.val)
      (lt_of_le_of_ne (b.sourceIndex_le w.val) w.property) (s w) (c w) (hc w) (mu w i) hm.1 hm.2
  refine b.properBruhatConeShift hKmin r hA hT j hsetup δ hδ φ rem D hD hrem k degree mu hneg ?_
  let : IsClosedImmersion (fam.p I).hom.hom.left := fam.isClosedImmersion_p I
  obtain ⟨R₀, hR₀⟩ := hproper
  obtain ⟨R₁, hR₁⟩ := fam.standardBruhatConstantTerm b hKI hKmin r hA hT rho hsmooth hKmax hrho φ hφ.1
  refine ⟨max R₀ R₁, fun lam hlam => ?_⟩
  have hregular (R' : ℝ) (hR' : R' ≤ max R₀ R₁) : r.IsRegularParameter hA hT R' lam :=
    fun α hα => hR'.trans_lt (hlam α hα)
  obtain ⟨hint, hsumCells, _⟩ := hR₁ lam (hregular R₁ (le_max_right ..))
  refine ⟨hR₀ lam (hregular R₀ (le_max_left ..)), fun w => ?_⟩
  refine ⟨b.bruhatCellInvariance hKmin φ hφ.1.2.1.1 hφ.1.1 lam w.val, hsumCells w.val, ?_⟩
  obtain ⟨part, heq, hpart⟩ := b.exists_cellOrbits hKmin rho hsmooth w.val φ (hSource w)
    (nonzero w) (c w) degree (hsum w) (fun nu hnu => (hc w).automorphic nu (hsubset w hnu))
    (fun nu hnu => (horbit w ⟨nu, hnu⟩).mono
      (Finset.le_sup (f := fun i : Σ w, ↥(nonzero w) => deg i.1 i.2)
        (Finset.mem_univ ⟨w, ⟨nu, hnu⟩⟩))) lam (hint w.val)
  refine ⟨fun i => part (mu w i), ?_, fun i => hpart (mu w i) (e w i).property⟩
  rw [heq, ← Finset.sum_attach (nonzero w) part]
  exact (Fintype.sum_equiv (e w) _ _ (fun _ => rfl)).symm

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData
