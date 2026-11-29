import Langlands.Global.AdelicIntertwiningAutomorphyReduction
import Langlands.Global.CuspidalTestExpansion.CosetExponent
import Langlands.Global.CuspidalTestExpansion.PieceIntegralExpansion

/-! # Affine labels of a Bruhat contribution to an Eisenstein constant term -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj BigOperators

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatPiece

open Langlands.GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G}

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Points" => AdelicGroupPoints F G

local notation "Param[" j "]" => ComplexCharacterParameter F (fam.P j)
local notation "quotientSubgroup[" j "]" =>
  parabolicQuotientSubgroup F (fam.p j) (fam.iU j) (fam.l j)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

private abbrev sourceRadical {I J I₁ J₁ : Idx} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I J I₁ J₁ n) :=
  fam.iU I₁ ≫ pc.source.inclusion ≫ fam.p I

private abbrev targetRadical {I J I₁ J₁ : Idx} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I J I₁ J₁ n) :=
  fam.iU J₁ ≫ pc.target.inclusion ≫ fam.p J

private abbrev cosets {I J I₁ J₁ : Idx} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I J I₁ J₁ n) :=
  RelativeRationalCosets F (pc.target.inclusion ≫ fam.p J) (fam.p J)

/-- The linear part of a Bruhat series label. It restricts the spectral parameter to the
smaller source, transports it by Levi conjugation and restricts it to the outer split
component. -/
def exponentSlope {I J I₁ J₁ : Idx} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I J I₁ J₁ n) (hJ : J₁ ≤ J) (π : fam.P J₁ ⟶ fam.M J₁) :
    Param[I] →ₗ[ℂ] Param[J] :=
  (fam.nestedExponentRestrict hJ).comp
    ((weylParameter (fam.l I₁) pc.conjugation π).comp (parameterRestrict pc.source.inclusion))

/-- The constant part of a Bruhat series label, obtained by transporting the normalized
source label and restoring the half modulus of the outer target. -/
def exponentOffset {I J I₁ J₁ : Idx} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I J I₁ J₁ n) (hJ : J₁ ≤ J) (π : fam.P J₁ ⟶ fam.M J₁)
    (ν : Param[I₁]) : Param[J] :=
  fam.nestedExponentRestrict hJ
      (weylParameter (fam.l I₁) pc.conjugation π (ν - halfModulusParameter F (fam.P I₁))) +
    halfModulusParameter F (fam.P J)

/-- The rational coset series of the intertwining integral for this Bruhat piece. -/
def cosetSeries {I J I₁ J₁ : Idx} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I J I₁ J₁ n) {K : Subgroup Points}
    (hK₁ : IsIwasawaCompact (pc.source.inclusion ≫ fam.p I) K)
    (φ : Points → ℂ) (lam : Param[I]) : Points → ℂ :=
  fun g => ∑' c : pc.cosets, hK₁.intertwiningIntegral (fam.iU I₁) pc.targetRadical n.val
    (subgroupConstantTerm F pc.sourceRadical φ) (parameterRestrict pc.source.inclusion lam)
    ((c.out : Points) * g)

private theorem pieceIntegral_rationalInvariant {I J I₁ J₁ : Idx} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I J I₁ J₁ n) {K : Subgroup Points}
    (hK₁ : IsIwasawaCompact (pc.source.inclusion ≫ fam.p I) K)
    {f : Points → ℂ} (hf : IsLeftInvariantUnder F G quotientSubgroup[I₁] f)
    (lam : Param[I₁]) :
    IsLeftInvariantUnder F G (rationalImage F (pc.target.inclusion ≫ fam.p J))
      (hK₁.intertwiningIntegral (fam.iU I₁) pc.targetRadical n.val f lam) := by
  have hincl := pc.source.inclusion_comp
  have hj : pc.targetRadical = fam.iU J₁ ≫ fam.p J₁ := by
    exact congrArg (fun i => fam.iU J₁ ≫ i) pc.target.inclusion_comp
  let hK' : IsIwasawaCompact (fam.p I₁) K := hK₁.of_range_eq (by rw [hincl])
  rw [(intertwining_congr_hom hincl hj hK₁ hK' (fam.iU I₁) n.val f lam).1,
    pc.target.inclusion_comp]
  have hU := fam.isUnipotentRadical I₁
  have hV := fam.isUnipotentRadical J₁
  have hL := (fam.isCompatible I₁).levi
  have hUinv : IsLeftInvariantUnder F G (parabolicUnipotentImage F (fam.p I₁) (fam.iU I₁)) f :=
    fun x hx g => hf x (Subgroup.mem_sup_left hx) g
  have hInv : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F (fam.p J₁) (fam.iU J₁) (fam.l J₁))
      (hK'.intertwiningIntegral (fam.iU I₁) (fam.iU J₁ ≫ fam.p J₁) n.val f lam) := by
    apply isLeftInvariantUnder_sup
    · intro x hx g
      exact hK'.intertwiningIntegral_radical_mul (fam.iU I₁) (fam.iU J₁ ≫ fam.p J₁) n.val
        hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent hU.1.isUnipotent hUinv lam ⟨x, hx⟩ g
    · rintro _ ⟨m, rfl⟩ g
      exact hK'.intertwiningIntegral_levi_rational_mul pc.weylLevi hU hL hV hf lam m g
  exact fun x hx g => hInv x
    (rationalImage_le_parabolicQuotientSubgroup (fam.p J₁) (fam.iU J₁) (fam.l J₁)
      (fam.isCompatible J₁).levi hV hx) g

/-- A summable Bruhat contribution has an affine-label expansion of the same degree as
its inducing constant term. Its labels are given by `exponentSlope` and `exponentOffset`. -/
def PieceSeriesExponentExpansionStatement {I J I₁ J₁ : Idx} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I J I₁ J₁ n) {K : Subgroup Points}
    (hK₁ : IsIwasawaCompact (pc.source.inclusion ≫ fam.p I) K)
    (hJ : J₁ ≤ J) (π : fam.P J₁ ⟶ fam.M J₁) : Prop :=
  fam.l J₁ ≫ π = 𝟙 (fam.M J₁) →
  ∀ (φ : Points → ℂ) (s : Finset Param[I₁]) (f : Param[I₁] → Points → ℂ) (k : ℕ),
    Continuous (fam.constantTerm I₁ φ) →
    IsLeftInvariantUnder F G quotientSubgroup[I₁] (fam.constantTerm I₁ φ) →
    fam.constantTerm I₁ φ = ∑ ν ∈ s, f ν →
    (∀ ν ∈ s, Continuous (f ν) ∧
      IsLeftInvariantUnder F G (parabolicUnipotentImage F (fam.p I₁) (fam.iU I₁)) (f ν) ∧
      fam.HasPolynomialOrbit I₁ ν k (f ν)) →
    ∀ lam : Param[I],
      let lam' := parameterRestrict pc.source.inclusion lam
      let C := subgroupConstantTerm F pc.sourceRadical φ
      (∀ y, Integrable (hK₁.intertwiningIntegrand (fam.iU I₁) pc.targetRadical n.val C lam' y)
        (intertwiningMeasure F (pc.source.inclusion ≫ fam.p I) (fam.iU I₁) pc.targetRadical
          (innerAdelicPoint F G n.val))) →
      (∀ g, Summable fun c : pc.cosets =>
        hK₁.intertwiningIntegral (fam.iU I₁) pc.targetRadical n.val C lam' ((c.out : Points) * g)) →
      ∃ terms : Param[I₁] → Points → ℂ,
        (∀ ν ∈ s, fam.HasPolynomialOrbit J
          (pc.exponentSlope hJ π lam + pc.exponentOffset hJ π ν) k (terms ν)) ∧
        pc.cosetSeries hK₁ φ lam = ∑ ν ∈ s, terms ν

set_option maxHeartbeats 3000000 in
theorem pieceSeries_exponentExpansion {I J I₁ J₁ : Idx} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I J I₁ J₁ n) {K : Subgroup Points}
    (hK₁ : IsIwasawaCompact (pc.source.inclusion ≫ fam.p I) K)
    (hJ : J₁ ≤ J) (π : fam.P J₁ ⟶ fam.M J₁) :
    pc.PieceSeriesExponentExpansionStatement hK₁ hJ π := by
  intro hπ φ s f k hCc hCinv hCsum hf lam
  dsimp only
  intro hint hsum
  have hCinvU : IsLeftInvariantUnder F G (parabolicUnipotentImage F (fam.p I₁) (fam.iU I₁))
      (fam.constantTerm I₁ φ) :=
    fun x hx g => hCinv x (Subgroup.mem_sup_left hx) g
  obtain ⟨hEq, hOrbit⟩ := fam.pieceIntegral_exponentExpansion pc hK₁ π
    hπ φ s f k hCc hCinvU hCsum hf lam hint
  have hCT : subgroupConstantTerm F pc.sourceRadical φ = fam.constantTerm I₁ φ :=
    subgroupConstantTerm_congr_hom (congrArg (fun i => fam.iU I₁ ≫ i) pc.source.inclusion_comp) φ
  have hp := pc.pieceIntegral_rationalInvariant hK₁
    (hCT.symm ▸ hCinv) (parameterRestrict pc.source.inclusion lam)
  obtain ⟨terms, ht, he⟩ := rationalCosetSumExponentExpansion fam pc.target hJ s _ k _ _
    hEq.symm (fun ν hν => (hOrbit ν hν).1) hp (fun g => (hsum g).norm)
  refine ⟨terms, fun ν hν => ?_, funext fun g => ?_⟩
  · have hparam := ht ν hν
    simp only [map_add, fam.nestedExponentRestrict_halfModulusParameter hJ] at hparam
    have hlabel : pc.exponentSlope hJ π lam + pc.exponentOffset hJ π ν =
        fam.nestedExponentRestrict hJ
            (weylParameter (fam.l I₁) pc.conjugation π (ν - halfModulusParameter F (fam.P I₁))) +
          fam.nestedExponentRestrict hJ
            (weylParameter (fam.l I₁) pc.conjugation π
              (parameterRestrict pc.source.inclusion lam)) +
          halfModulusParameter F (fam.P J) := by
      simp only [exponentSlope, exponentOffset, LinearMap.comp_apply]
      abel
    rw [hlabel]
    exact hparam
  · rw [Finset.sum_apply]
    exact he g

end Langlands.Global.StandardParabolicFamily.StandardBruhatPiece
