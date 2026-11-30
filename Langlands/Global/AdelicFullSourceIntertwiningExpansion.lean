import Langlands.Global.AdelicRelativeEisensteinBasis
import Langlands.Global.AdelicIntertwiningSquareIntegrableExpansionStatement
import Langlands.Global.AdelicStandardConstantTerm
import Langlands.Global.CuspidalTestExpansion.FullPiece
import Langlands.Global.AdelicCharacterParameterPullback

/-! # Finite intertwining expansions of full-source Bruhat cells -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Group.RelativeWeylIndexing

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  {K : Subgroup (AdelicGroupPoints F G)}
  (hKI : IsIwasawaCompact (fam.p I) K)
  (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A I).toGrp) (hT : IsSplitTorus r.data.T.toGrp)

local notation "Param[" L "]" => ComplexCharacterParameter F (fam.P L)
local notation "Fun" => AdelicGroupPoints F G → ℂ
local notation "calcG" => adelicDifferentialCommutator_of_smooth F G hsmooth

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem heightPower_congr_parabolic {P : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine P.X.left] {p q : P ⟶ G} (hpq : p = q)
    (hP : IsIwasawaCompact p K) (hQ : IsIwasawaCompact q K)
    (mu : ComplexCharacterParameter F P) (g : AdelicGroupPoints F G) :
    hP.heightPower mu g = hQ.heightPower mu g := by
  subst q
  rfl

set_option maxHeartbeats 3700000 in
private theorem exists_fullSourcePieceExpansion
    (hExpansion : IntertwiningSquareIntegrableExpansionStatement)
    {I₁ J₁ : StandardIndex F G fam.i fam.ν} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I J I₁ J₁ n) (hI₁ : I₁ = I)
    (π : fam.P J₁ ⟶ fam.M J₁) (hπ : fam.l J₁ ≫ π = 𝟙 (fam.M J₁))
    (hKmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho)
    (φ : Fun) (hφ : IsSquareIntegrableInducedForm K hKI.isCompact rho hsmooth calcG
      (fam.p I) (fam.iU I) (fam.l I) φ) :
    let hK₁ := ((pc.iwasawa K hKmin).1)
    let hKJ₁ := ((pc.iwasawa K hKmin).2)
    ∃ (k : ℕ) (ψ : Fin k → Fun) (coeff : Fin k → Param[I] → ℂ) (D : Set Param[I]),
      (∀ q, IsSquareIntegrableInducedForm K hKJ₁.isCompact rho hsmooth calcG
        (fam.p J₁) (fam.iU J₁) (fam.l J₁) (ψ q)) ∧
      Set.range (imaginaryParameter F (fam.P I)) ⊆ D ∧
      (∀ q, IsMeromorphicInCoordinatesOn (coeff q) D) ∧
      ∃ R, ∀ lam, r.IsRegularParameter hA hT R lam → ∀ g,
        let mu := parameterRestrict pc.source.inclusion lam
        let lam' := weylParameter (fam.l I₁) pc.conjugation π mu
        let f := subgroupConstantTerm F (fam.iU I₁ ≫ pc.source.inclusion ≫ fam.p I) φ
        hKJ₁.heightPower (-lam') g * hK₁.intertwiningIntegral (fam.iU I₁)
          (fam.iU J₁ ≫ pc.target.inclusion ≫ fam.p J) n.val f mu g =
          ∑ q, coeff q lam * ψ q g := by
  subst I₁
  let r' : ParabolicRootPresentation (fam.p J₁) (fam.l J₁) (fam.a J₁) :=
    ⟨⟨fam.T, fam.i, fam.ν, J₁.val, fam.f J₁⟩, fam.isCompatible J₁⟩
  let hKJ₁ := ((pc.iwasawa K hKmin).2).of_range_eq (by rw [pc.target.inclusion_comp])
  let : IsClosedImmersion (fam.p I).hom.hom.left := fam.isClosedImmersion_p I
  let : IsClosedImmersion (fam.p J₁).hom.hom.left := fam.isClosedImmersion_p J₁
  let : IsClosedImmersion (fam.iU I ≫ fam.p I).hom.hom.left := fam.closedU I
  let : IsClosedImmersion (fam.iU J₁ ≫ fam.p J₁).hom.hom.left := fam.closedU J₁
  have hp := pc.source.inclusion_comp
  have hInc : pc.source.inclusion = 𝟙 (fam.P I) := by
    apply ((fam.isCompatible I).parabolic.isClosedSubgroup.isRepresentedBy_range).hom_ext
    simpa only [Category.id_comp] using hp
  have ht : fam.iU J₁ ≫ pc.target.inclusion ≫ fam.p J = fam.iU J₁ ≫ fam.p J₁ := by
    rw [pc.target.inclusion_comp]
  let : IsClosedImmersion (pc.source.inclusion ≫ fam.p I).hom.hom.left := by rw [hp]; infer_instance
  let : IsClosedImmersion (fam.iU I ≫ pc.source.inclusion ≫ fam.p I).hom.hom.left := by
    rw [hp]; infer_instance
  let : IsClosedImmersion (fam.iU J₁ ≫ pc.target.inclusion ≫ fam.p J).hom.hom.left := by
    rw [ht]; infer_instance
  have hφI : fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho I φ := hφ.1
  have hct : subgroupConstantTerm F (fam.iU I ≫ pc.source.inclusion ≫ fam.p I) φ = φ :=
    (subgroupConstantTerm_congr_hom (by rw [hp]) φ).trans
      (fam.constantTerm_eq_self_of_automorphicOn I hφI)
  obtain ⟨k, ψ, coeff, D, hψ, hD, hcoeff, R, hR⟩ :=
    hExpansion F G (fam.P I) (fam.M I) (fam.U I) (fam.P J₁) (fam.M J₁) (fam.U J₁) (fam.A I) (fam.A J₁)
      (fam.p I) (fam.iU I) (fam.l I) (fam.a I) r hA hT (fam.p J₁) (fam.iU J₁) (fam.l J₁)
      (fam.a J₁) r' π n.val pc.conjugation fam.connectedReductive
      (fam.isUnipotentRadical I) (fam.isUnipotentRadical J₁)
      (Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication r'
        fam.connectedReductive (fam.isUnipotentRadical J₁)) hπ pc.weylLevi
      K hKI hKJ₁ rho hsmooth calcG φ hKmax hrho hφ
  refine ⟨k, ψ, coeff, D, hψ, hD, hcoeff, R, fun lam hlam g => ?_⟩
  have hparam : parameterRestrict pc.source.inclusion lam = lam := by
    rw [hInc, complexCharacterParameterPullback_id]
    rfl
  let v := weylParameter (fam.l I) pc.conjugation π lam
  have hheight := heightPower_congr_parabolic pc.target.inclusion_comp ((pc.iwasawa K hKmin).2) hKJ₁ (-v) g
  have hInt := congrFun (intertwining_congr_hom hp ht ((pc.iwasawa K hKmin).1)
    hKI (fam.iU I) n.val φ lam).1 g
  dsimp only
  rw [hct, hparam, hheight, hInt]
  exact hR lam hlam g

namespace StandardBruhatConstantTermData

variable (b : fam.StandardBruhatConstantTermData I J)

/-- Finite expansion of the actual normalized full-source value through the
square-integrable intertwining expansion theorem. -/
def FullSourceIntertwiningExpansionStatement : Prop :=
  IntertwiningSquareIntegrableExpansionStatement →
  IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
  ∀ (φ : Fun), IsSquareIntegrableInducedForm K hKI.isCompact rho hsmooth calcG
    (fam.p I) (fam.iU I) (fam.l I) φ →
  ∀ w : b.FullSourceIndex,
    ∃ (k : ℕ) (ψ : Fin k → Fun) (coeff : Fin k → Param[I] → ℂ) (D : Set Param[I]),
      (∀ q, IsSquareIntegrableInducedForm K (b.targetIwasawa hKmin w.val).isCompact rho hsmooth calcG
        (fam.p (b.targetIndex w.val)) (fam.iU (b.targetIndex w.val)) (fam.l (b.targetIndex w.val)) (ψ q)) ∧
      Set.range (imaginaryParameter F (fam.P I)) ⊆ D ∧
      (∀ q, IsMeromorphicInCoordinatesOn (coeff q) D) ∧
      ∃ R, ∀ lam, r.IsRegularParameter hA hT R lam → ∀ g,
        b.normalizedIntertwiningValue hKmin w.val φ lam g = ∑ q, coeff q lam * ψ q g

set_option maxHeartbeats 2000000 in
theorem fullSourceIntertwiningExpansion :
    b.FullSourceIntertwiningExpansionStatement hKI hKmin rho hsmooth r hA hT := by
  intro hExpansion hKmax hrho φ hφ w
  exact exists_fullSourcePieceExpansion hKI hKmin rho hsmooth r hA hT hExpansion (b.piece w.val)
    w.property (b.targetLeviRetraction w.val) (b.targetLeviRetraction_comp w.val) hKmax hrho φ hφ

end StandardBruhatConstantTermData
end Langlands.Global.StandardParabolicFamily
