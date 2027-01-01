import Langlands.Endoscopy.Weighted.OrdinaryDiscComparison
import Langlands.Endoscopy.Nonstandard.LaurentPinnedProof
import Langlands.Ngo.CameralLieCentralizer
import Langlands.Ngo.CameralTwistedFixedProof
import Langlands.Ngo.CameralTwistedRootProof
import Langlands.Ngo.CameralTwistedComparisonProof
import Langlands.Ngo.TwistedRegularComparisonProof
import Langlands.Ngo.TwistedRegularOrbitProof
import Langlands.Ngo.TwistedCentralizerComparisonProof

/-! # Characteristic maps in ordinary Laurent frames -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel.DiscFrame.FramedLevi

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme Lie Langlands.Endoscopy.Nonstandard
open Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures LaurentTangent
open Langlands.Ngo Langlands.Ngo.PointedDatum Langlands.Ngo.Nonstandard ToralTwist
open scoped ValuativeRel _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 16000
attribute [local instance] LocalField.Laurent.valuativeRel laurentAlgebra laurentSepAlgebra

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {k : Type} [Field k] [Algebra k ↥𝒪[F]] {D : BasedDatum.{0,0,0}}
  {Γ : Type} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {ρ : Γ →* basedAutomorphisms D.datum D.base}
  {P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F])) (basedAutomorphisms D.datum D.base)}
  {a : DiscFrame π ρ P} (L : FramedLevi k a)
  (M : ToralTwist (Spec.algebraMap k ↥𝒪[F]) P (basedAutomorphisms D.datum D.base).subtype)

local notation "f₀" => Spec.algebraMap k 𝒪[F]

/-- A descended Kostant section with normalized cameral evaluation, on the
pinned group used for the full Levi model. -/
structure Kostant where
  I : RelativeVector L.C.B.group
  Z : RelativeVector L.C.G
  V : RelativeVector L.frame.H
  W : RelativeVector ((GroupScheme.baseChange f₀).obj L.frame.H)
  U : RelativeVector L.frame.B.bundle
  differential : U.X ≅ I.X
  natural : IsRelativeVectorIso L.frame.model U I differential
  χ : vectorScheme L.frame.H ⟶ toralBase k L.frame.pin.rootDatum
  ε : toralBase k L.frame.pin.rootDatum ⟶ vectorScheme L.frame.H
  pair : ToralTwist.KostantPair L.frame.pin L.frame.e M
    (τ := L.frame.pin.basedRootDatumAutLift.comp L.frame.β) L.frame.B V W U χ ε
  cameral : ToralTwist.KostantPair.CameralData (β := L.frame.β) pair

namespace Kostant
open private Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures.affine_of_model from
  Langlands.Endoscopy.Nonstandard.LaurentPinnedProof

theorem nonempty (hk : GoodCharacteristic k D.base) : Nonempty (L.Kostant M) := by
  let fr := L.frame
  have hchar : GoodCharacteristic k fr.pin.base := by
    unfold GoodCharacteristic
    rw [← coxeterBound_map fr.e, fr.based]
    exact hk
  let _ : IsAffineHom fr.B.bundle.X.hom :=
    Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures.affine_of_model fr.model
  obtain ⟨I⟩ := (relativeVectorAffine.2 L.C.B.group).1
  obtain ⟨Z⟩ := (relativeVectorAffine.2 L.C.G).1
  obtain ⟨V⟩ := (relativeVectorAffine.2 fr.H).1
  obtain ⟨W⟩ := (relativeVectorBaseChange.2.1 f₀ V).1
  obtain ⟨U⟩ := (relativeVectorAffine.2 fr.B.bundle).1
  obtain ⟨d, hd, _⟩ := relativeVectorBaseChange.1 fr.model U I
  obtain ⟨b, hb, _⟩ := chevalleyRestriction k fr.H fr.pin hchar
  let χ := characteristicMapOf fr.pin b
  have hχ : IsCharacteristicMap fr.pin χ := ⟨b, hb, rfl⟩
  obtain ⟨ε, hε, _⟩ := kostantSection k fr.H fr.pin hchar χ hχ
  let pair := ToralTwist.pinnedPairOfLift fr.pin fr.e fr.β fr.action M fr.B V W U hchar hχ hε
  obtain ⟨cam⟩ := pair.cameralData_nonempty hchar fr.action twistedRegularOrbit
    cameralTwistedFixed cameralTwistedRoot cameralTwistedComparison twistedCentralizerComparison
    twistedRegularComparison
  exact ⟨I, Z, V, W, U, d, hd, χ, ε, pair, cam⟩

end Kostant
end

namespace Kostant
variable {k : Type} [Field k] [Finite k] {D : BasedDatum.{0,0,0}}
  {Γ : Type} [Group Γ] [Finite Γ] {π : UnramifiedQuotient (LaurentSeries k) Γ}
  {ρ : Γ →* basedAutomorphisms D.datum D.base}
  {P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[LaurentSeries k])) (basedAutomorphisms D.datum D.base)}
  {a : DiscFrame π ρ P} (L : FramedLevi k a)
  (M : ToralTwist (Spec.algebraMap k ↥𝒪[LaurentSeries k]) P (basedAutomorphisms D.datum D.base).subtype)

local notation "F" => LaurentSeries k
local notation "K" => SeparableClosure (LaurentSeries k)
variable {L M} (S : L.Kostant M)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {e : E ≃ₗ[ℝ] RealCocharacters D} (Y : LocalLieFamily L.C e)
  (b : RegularParameter π (ambientAction ρ) Set.univ)

/-- Characteristic of the actual representative in the full Levi. -/
def parameter : Over.mk (laurentPoint k) ⟶ M.base.bundle :=
  LaurentTangent.genericPoint L.C.B S.I S.Z (targetMapLinear L.C.i F (Y.y b)) ≫
    S.differential.inv ≫ S.pair.pair.characteristic

/-- In the prescribed outer frame this characteristic is the orbit of the
original split Cartan point. -/
theorem chart (X : ToralPoint D K) (hx : toralOrbit Set.univ X = b.val) :
    M.space.chart a.q (toralPointMorphism X) ≫ M.cover =
      geometricProjection (laurentPoint k) K ≫ S.parameter Y b := by
  obtain ⟨C⟩ := LocalLieFamily.OrdinaryChart.nonempty Y
    (GeometricLie.weylUnitCentralizer _ L.C.P.toSplitPinning) b X hx
  let x := targetMapLinear L.C.i F (Y.y b)
  refine LaurentFrame.characteristic L.frame M S.V S.W S.U S.I S.Z S.differential S.natural
    S.pair x (C.g ≫ L.C.i.hom.hom) C.z.ξ ?_ X ?_
  · have he : (GeometricLie.extend K L.C.G x).val = targetMapLinear L.C.i K
        (GeometricLie.extend K L.C.M (Y.y b)).val :=
      (lieKernelHomLinear_map L.C.i (Algebra.ofId F K) (Y.y b)).symm
    rw [he, ← lieKernelHomLinear_adjoint, C.hg]
    exact congrArg Additive.ofMul (Subtype.ext (Category.assoc _ _ _))
  · intro u
    have hval := C.z.tangent (L.C.L.weight u)
    rw [C.hz, L.C.L.coordinates_apply] at hval
    exact hval

end Kostant
end Langlands.Endoscopy.Weighted.LocalModel.DiscFrame.FramedLevi

namespace Langlands.Ngo.PointedDatum.DiscComparison
open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.Endoscopy Langlands.Endoscopy.Weighted LocalModel Langlands.Endoscopy.Nonstandard
open Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
open Langlands.Ngo.Nonstandard ToralTwist
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 16000
attribute [local instance] LocalField.Laurent.valuativeRel laurentAlgebra laurentSepAlgebra

variable {k : Type} [Field k] [Finite k] {D : BasedDatum.{0,0,0}}
  {Γ : Type} [Group Γ] [Finite Γ] [TopologicalSpace Γ]
  {ρG : Γ →* basedAutomorphisms D.datum D.base} {d : PointedDatum D ρG}
  {π : UnramifiedQuotient (LaurentSeries k) Γ} {R : DiscReduction d π}
  (M : DiscComparison k R)

local notation "K" => SeparableClosure (LaurentSeries k)

theorem sections (hk : GoodCharacteristic k D.base) :
    Nonempty (M.G.Kostant M.A) ∧ Nonempty (M.H.Kostant M.B) :=
  ⟨DiscFrame.FramedLevi.Kostant.nonempty M.G M.A hk,
    DiscFrame.FramedLevi.Kostant.nonempty M.H M.B (d.positive.goodCharacteristic hk)⟩

/-- Transfer of the characteristic of the endoscopic representative gives
the characteristic of the ambient one. Both are generically regular and
the endoscopic characteristic extends to the disc. -/
theorem parameters (S : M.G.Kostant M.A) (T : M.H.Kostant M.B)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {e : E ≃ₗ[ℝ] RealCocharacters D} {e' : E ≃ₗ[ℝ] RealCocharacters d.H}
    (Y : LocalLieFamily M.G.C e) (Z : LocalLieFamily M.H.C e')
    (b : IntegralRegularParameter π d.parameterAction d.rootSet) :
    let c := T.parameter Z (d.restriction.map b.val)
    S.parameter Y (d.ambientImage b.val) = c ≫ M.ν ∧
    (c ≫ M.ν).left ⁻¹ᵁ M.A.regular = ⊤ ∧ c.left ⁻¹ᵁ M.B.regular = ⊤ ∧
    ∃ s : Over.mk (𝟙 (Spec (CommRingCat.of ↥𝒪[LaurentSeries k]))) ⟶ M.B.base.bundle,
      c.left = laurentPoint k ≫ s.left := by
  obtain ⟨X, hx, -⟩ := b.val.property.1
  have hG := S.chart Y (d.ambientImage b.val) X (d.ambientImage_projects b.val X hx)
  have hH := T.chart Z (d.restriction.map b.val) X (d.restriction.map_rep hx)
  obtain ⟨h, hreg, hreg', he⟩ := M.extend b X hx _ hH
  have := Langlands.GroupScheme.FieldPoints.effectiveEpi_specMap (LaurentSeries k) K
  have : Epi (geometricProjection (laurentPoint k) K).left :=
    inferInstanceAs (Epi (Spec.map (CommRingCat.ofHom (algebraMap (LaurentSeries k) K))))
  have : Epi (geometricProjection (laurentPoint k) K) := Over.epi_of_epi_left _
  exact ⟨(cancel_epi (geometricProjection (laurentPoint k) K)).mp (hG.symm.trans h),
    hreg, hreg', he⟩

end Langlands.Ngo.PointedDatum.DiscComparison
