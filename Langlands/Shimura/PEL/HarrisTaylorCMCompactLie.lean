import Langlands.Shimura.PEL.HarrisTaylorCMCompactPolarizedAction
import Langlands.Shimura.PEL.HarrisTaylorCMDeterminantLocality
import Langlands.AbelianScheme.RationalIsoRelativeDimensionProof
import Langlands.AlgebraicGeometry.OverMorphismPropertyTransport
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # The Lie determinant and dimension of the descended Harris CM action -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open GroupScheme.Tate (Index)

private theorem app_ext_of_flat_cover {S : Scheme.{0}} {K : Type} {T : K → Scheme.{0}}
    (b : ∀ i, T i ⟶ S) (hb : ∀ i, Flat (b i))
    (hcov : ∀ x : S, ∃ (i : K) (y : T i), b i y = x) (V : S.Opens) (s t : Γ(S, V))
    (h : ∀ i, (b i).app V s = (b i).app V t) : s = t := by
  apply TopCat.Presheaf.section_ext S.sheaf V s t
  intro x hx
  obtain ⟨i, y, rfl⟩ := hcov x
  let f := b i
  let : Flat f := hb i
  have hflat : (f.stalkMap y).hom.FaithfullyFlat := by
    algebraize [(f.stalkMap y).hom]
    exact @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap f y) (f.toLRSHom.prop y)
  apply hflat.injective
  let g := (T i).presheaf.germ (f ⁻¹ᵁ V) y (show y ∈ f ⁻¹ᵁ V from hx)
  calc
    _ = g (f.app V s) := f.germ_stalkMap_apply V y hx s
    _ = g (f.app V t) := congrArg (fun u : Γ(T i, f ⁻¹ᵁ V) => g u) (h i)
    _ = _ := (f.germ_stalkMap_apply V y hx t).symm

private theorem hasRelativeDimension_of_connected_chart
    {S T : Scheme.{0}} [ConnectedSpace S] {Ω : Type} [Field Ω]
    (z : Spec (.of Ω) ⟶ T) (b : T ⟶ S) (B : AbelianScheme S) {g : ℕ}
    (h : ((AbelianScheme.baseChange b).obj B).HasRelativeDimension g) : B.HasRelativeDimension g := by
  let : ConnectedSpace B.X.left := GeometricallyConnected.connectedSpace B.X.hom B.X.hom.isOpenMap
  obtain ⟨m, hm⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _ B.X.hom B.smooth inferInstance
  let B' := (AbelianScheme.baseChange b).obj B
  let BΩ := (AbelianScheme.baseChange z).obj B'
  let : Subsingleton (Spec (.of Ω)) := inferInstanceAs (Subsingleton (PrimeSpectrum Ω))
  let : ConnectedSpace BΩ.X.left := GeometricallyConnected.connectedSpace_of_subsingleton BΩ.X.hom
  have hmΩ : BΩ.HasRelativeDimension m := hasRelativeDimension_baseChange B' m
    (hasRelativeDimension_baseChange B m hm b) z
  have hgΩ : BΩ.HasRelativeDimension g := hasRelativeDimension_baseChange B' g h z
  exact (RationalIsoRelativeDimension.relDim_unique_of_field BΩ.X.hom hmΩ hgΩ) ▸ hm

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (P : Prerequisites.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

local notation "Bases" => AdmissibleCMBaseCategory D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
local notation "tower" => unpointedClassTower D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality compatibility h htor
local notation "DescentFamily" => CompactTateCMDescentFamily D C P compatibility h htor

omit [IsCMField F] in
private theorem normalizedDeterminant_of_flat_cover {S : Scheme.{0}} {K : Type} {T : K → Scheme.{0}}
    (b : ∀ i, T i ⟶ S) (hb : ∀ i, Flat (b i))
    (hcov : ∀ x : S, ∃ (i : K) (y : T i), b i y = x) (p : S ⟶ Spec (.of F))
    (B : AbelianScheme S) (ρ : A →ₐ[ℚ] End0 B) (hnat : LieBaseChangeNaturalityStatement S)
    (h : ∀ i, D.HarrisTaylorCMRationalLieDeterminantCondition C (b i ≫ p)
      ((AbelianScheme.baseChange (b i)).obj B) ((rationalBaseChangeEnd (b i) B).comp ρ)) :
    D.HarrisTaylorCMRationalLieDeterminantCondition C p B ρ := by
  let hΦ := isCMSection_harrisCMSection E (algebraMap L F) τ₀
  let s := D.harrisTaylorReflexStructure C p
  have hloc (i : K) := (D.harrisTaylorCMRationalLieDeterminantCondition_iff C (b i ≫ p)
    ((AbelianScheme.baseChange (b i)).obj B) ((rationalBaseChangeEnd (b i) B).comp ρ)).mp (h i)
  apply (D.harrisTaylorCMRationalLieDeterminantCondition_iff C p B ρ).mpr
  intro κ _ a U I _ e V
  apply MvPolynomial.ext
  intro m
  apply app_ext_of_flat_cover b hb hcov V.left
  intro i
  let f := b i
  have hi := hloc i
  rw [D.harrisTaylorReflexStructure_comp C p f] at hi
  have hk := hi κ a (f ⁻¹ᵁ U) I (lieBaseChangeChart f B e)
    (Over.mk ((TopologicalSpace.Opens.map f.base).map V.hom))
  have hmap :
      MvPolynomial.map (f.app V.left).hom
          (lieRationalSectionDeterminant s B (D.harrisRationalOrderAction C B ρ) e a V) =
        MvPolynomial.map (f.app V.left).hom
          (D.harrisReflexSectionDeterminant C hΦ s a V.left) := by
    rw [lieRationalSectionDeterminant_baseChange_of_naturality s f B _ hnat e a V,
      D.harrisReflexSectionDeterminant_pullback C hΦ s f a V.left]
    exact hk
  simpa only [MvPolynomial.coeff_map] using congrArg (fun q => q.coeff m) hmap

namespace CompactTateCMDescentFamily

open GroupScheme.Descent

local notation "PolarizedDescent" => PolarizedCoverDescent D C P compatibility h htor
local notation "atChart" => PolarizedCoverDescent.comparisonAtChart D C P compatibility h htor
local notation "actionAt" => PolarizedCoverDescent.actionAtChart D C P compatibility h htor
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

set_option maxHeartbeats 3600000 in
/-- The normalized Lie determinant and prescribed relative dimension hold on
the descended abelian scheme with its rational action. -/
theorem PolarizedCoverDescent.determinantDimensionCondition
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (het : ∀ i, Etale (g i).hom.left)
    (hcov : ∀ x : S.obj.left, ∃ (i : K) (y : (W i).obj.left), (g i).hom.left y = x) :
    D.HarrisTaylorCMDeterminantDimensionCondition C S.obj.hom R.abelian ρ := by
  let := auxiliaryStarRing D C
  let b (i : K) := (g i).hom.left
  constructor
  · have hb (i : K) : Flat (b i) := by
      let : Etale (b i) := het i
      infer_instance
    apply normalizedDeterminant_of_flat_cover D C (T := fun i => (W i).obj.left)
      b hb hcov S.obj.hom R.abelian ρ S.property.lieNaturality
    intro i
    let X := (M.representative i).data.1
    let e := PolarizedCoverDescent.actionIsoAtChart D C P compatibility h htor R ρ hρ i
    have hp : b i ≫ S.obj.hom = (W i).obj.hom := Over.w (g i).hom
    rw [hp]
    apply (D.harrisTaylorCMRationalLieDeterminantCondition_iso C (W i).obj.hom
      ((rationalBaseChangeEnd (b i) R.abelian).comp ρ) X.actionObj.action
      (RationalAlgebraAction.underlyingIso e) (RationalAlgebraAction.intertwines e.hom)).mpr
    exact (positiveObjectCondition_iff D C P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
      (W i).obj.hom X).mp (M.representative i).good
  · let i := (hcov (Classical.arbitrary S.obj.left)).choose
    let z := Classical.arbitrary (HarrisGeometricPoint (W i).obj.left)
    apply hasRelativeDimension_of_connected_chart z.hom (b i) R.abelian
    let e := (Grp.forget _).mapIso (grpIso (atChart R i))
    exact Langlands.AlgebraicGeometry.prop_hom_of_overIso
      (@SmoothOfRelativeDimension (Module.finrank ℚ E * n ^ 2)) e (M.representative i).numerical.1

set_option maxHeartbeats 3600000 in
/-- Bundle the global positive polarized action with the two object tests of
the normalized Harris CM class tower. -/
def PolarizedCoverDescent.normalizedAction
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (het : ∀ i, Etale (g i).hom.left)
    (hcov : ∀ x : S.obj.left, ∃ (i : K) (y : (W i).obj.left), (g i).hom.left y = x)
    (naturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) :
    {X : PositivePolarizedAction D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := S.obj.left) //
      PositiveObjectCondition D C hΦ P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability P.square P.universality
        (D.harrisTaylorReflexStructure C S.obj.hom) X ∧
      HarrisNumericalWeilLevel.NumericalObjectCondition D C P.preservation P.composition
        P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
        L S.obj.hom X} := by
  let i := (hcov (Classical.arbitrary S.obj.left)).choose
  let X := PolarizedCoverDescent.polarizedAction D C P compatibility h htor R ρ hρ naturality G0 i
  refine ⟨X, ?_⟩
  exact (determinantDimensionCondition_iff D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality S.obj.hom X).mp
    (PolarizedCoverDescent.determinantDimensionCondition D C P compatibility h htor R ρ hρ het hcov)

end CompactTateCMDescentFamily

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
