import Langlands.Global.AdelicLeviFibreCuspidality
import Langlands.Global.AdelicSquareIntegrableLeviSliceAutomorphy
import Langlands.Global.AdelicSplitProfileLeviPairing

/-! # The cusp forms carried by the Levi slices of an inducing function -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions RepresentationGrowth
  PositiveRealTorus ParabolicIwasawaMeasure

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "p" => fam.p J
local notation "l" => fam.l J
local notation "j" => l ≫ p
local notation "leviMap" => map F M G j
local notation "Kinf" => K.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G))
local notation "B" => relativePositiveSubgroup j (fam.a J)

set_option maxHeartbeats 1400000 in
/-- The compact translates of a cuspidal inducing function restrict to
actual cusp forms on the Levi. Automorphy comes from restriction and
cuspidality from the constant terms along smaller parabolics. -/
theorem isLeviCuspForm_inducingCompactSlice (hK : IsMaximalCompactSubgroup F G K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hρ : IsClosedSubgroup rho)
    {sourceForm : A → ℂ} (hForm : fam.IsAutomorphicOn hsmooth Kinf rho J sourceForm)
    (hcusp : fam.IsCuspidalAlong J sourceForm) (k : K) :
    fam.IsLeviCuspForm Kinf rho J (fam.leviFibre J sourceForm k.val) := by
  refine ⟨?_, fam.leviFibreCuspidality J sourceForm hForm.2.1.1 hForm.1 hcusp k.val⟩
  have hSub : fam.leviInfiniteCompact Kinf J =
      (K.comap (leviMap).toMonoidHom).comap (ofInfinite F M).toMonoidHom := by
    ext x
    change ofInfinite F G ((M).affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) x) ∈ K ↔
      leviMap (ofInfinite F M x) ∈ K
    rw [map_ofInfinite]
  change IsAutomorphicFunctionOn F M (fam.leviSmooth J)
    (adelicDifferentialCommutator_of_smooth F M (fam.leviSmooth J)) (rationalSubgroup F M)
    (fam.leviInfiniteCompact Kinf J) (rho.restrict j) (fam.leviFibre J sourceForm k.val)
  rw [hSub]
  have ht := isAutomorphicFunctionOn_translatedLeviRestriction
    (hsM := fam.leviSmooth J)
    (hcM := adelicDifferentialCommutator_of_smooth F M (fam.leviSmooth J))
    fam.connectedReductive (fam.isCompatible J).parabolic (fam.isUnipotentRadical J)
    (fam.isCompatible J).levi hK hρ hForm k
  have heq : translatedLeviRestriction (q := p) l k.val sourceForm =
      fam.leviFibre J sourceForm k.val := by
    funext m
    change sourceForm (leviMap m * k.val) = sourceForm (leviMap m * k.val)
    rfl
  rw [← heq]
  exact ht

/-- In a relative Iwasawa slice the positive split point acts by a scalar
on the preceding cusp form. -/
theorem isLeviCuspForm_inducingSplitCompactSlice
    (hK : IsMaximalCompactSubgroup F G K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hρ : IsClosedSubgroup rho)
    {sourceForm : A → ℂ} (hForm : fam.IsAutomorphicOn hsmooth Kinf rho J sourceForm)
    (hcusp : fam.IsCuspidalAlong J sourceForm)
    (hψsplit : IsSplitComponentEquivariant p l sourceForm) (b : B) (k : K) :
    fam.IsLeviCuspForm Kinf rho J (fam.leviFibre J sourceForm (fam.relativeSplitPoint J b * k.val)) := by
  refine ⟨?_, fam.leviFibreCuspidality J sourceForm hForm.2.1.1 hForm.1 hcusp _⟩
  let W := automorphicFunctionsOn (rationalSubgroup F M) (fam.leviInfiniteCompact Kinf J)
    (rho.restrict j) (fam.leviSmooth J)
    (adelicDifferentialCommutator_of_smooth F M (fam.leviSmooth J))
  let w := fam.leviFibre J sourceForm k.val
  let c := fam.halfModulus J (fam.relativeParabolicSplitPoint J b)
  have hw : w ∈ W := (fam.isLeviCuspForm_inducingCompactSlice J hK rho hsmooth hρ hForm hcusp k).1
  have heq : fam.leviFibre J sourceForm (fam.relativeSplitPoint J b * k.val) = c • w := by
    funext m
    exact fam.splitComponentEquivariant_relativeLeviSlice J hψsplit b m k.val
  rw [heq]
  exact W.smul_mem c hw

end Langlands.Global.StandardParabolicFamily
