import Langlands.Endoscopy.CoTempered.FlagSupport
import Langlands.GroupScheme.HomImageEmbedding
import Langlands.GroupScheme.GeneralLinearSmoothProof
import Langlands.GroupScheme.Dynamic.GeneralLinearOrbit
import Langlands.GroupScheme.Dynamic.ClosedSubgroup

/-! # Rational block tests for the two dynamic flags -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining BlockOrders
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {N : ℕ} {ρ : MatrixRepresentation G (Fin N)}
local notation "R₀" => CommRingCat.of F
local notation "T₀" => Over.mk (𝟙 (Spec (R₀)))

private theorem entry_zero (ρ : MatrixRepresentation G (Fin N)) (x : rationalPoints G) (i j : Fin N) :
    (ρ.pointMatrix (T₀) x).val i j = 0 ↔ (ρ.rationalMatrix x).val i j = 0 := by
  let φ := (Scheme.ΓSpecIso (R₀)).commRingCatIsoToRingEquiv
  change _ ↔ φ ((ρ.pointMatrix (T₀) x).val i j) = 0
  rw [← map_zero φ, φ.injective.eq_iff]

private theorem entry_one (ρ : MatrixRepresentation G (Fin N)) (x : rationalPoints G) (i j : Fin N) :
    (ρ.pointMatrix (T₀) x).val i j = (1 : Matrix (Fin N) (Fin N) Γ(Spec (R₀), ⊤)) i j ↔
      (ρ.rationalMatrix x).val i j = (1 : Matrix (Fin N) (Fin N) F) i j := by
  by_cases h : i = j
  · subst j
    let φ := (Scheme.ΓSpecIso (R₀)).commRingCatIsoToRingEquiv
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
    change _ ↔ φ ((ρ.pointMatrix (T₀) x).val i i) = 1
    rw [← map_one φ, φ.injective.eq_iff]
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h]
    exact entry_zero ρ x i j

/-- A closed matrix embedding reads the three rational subgroups from the
negative diagonal weights. Equal ranks keep the whole diagonal block. -/
theorem blocks_of_dynamic [TopologicalSpace (rationalPoints G)] (D : Parabolic (rationalPoints G))
    (s : Fin N → ℤ) (χ : (Gm (Spec (R₀))).toGrp ⟶ G)
    (hc : IsClosedSubgroup ρ)
    (hχ : χ ≫ ρ = GeneralLinear.diagonalCocharacter (Fin N) (R₀) (-s))
    (hP : D.P = (Dynamic.parabolic χ).rationalPoints)
    (hM : D.M = (Dynamic.centralizer χ).rationalPoints)
    (hU : D.N = (Dynamic.unipotent χ).rationalPoints) :
    BlockOrders.Blocks ρ.rationalMatrix D s := by
  constructor
  · intro x
    rw [hP]
    change x ∈ (Dynamic.parabolic χ).carrier (T₀) ↔ _
    rw [Dynamic.parabolic_eq_comap_of_isClosedSubgroup χ ρ hc, SubgroupFunctor.mem_comap, hχ,
      GeneralLinear.parabolic_diagonalCocharacter, GeneralLinear.mem_blockParabolic]
    simp only [Pi.neg_apply, neg_lt_neg_iff]
    exact ⟨fun h i j hij => (entry_zero ρ x i j).mp (h i j hij),
      fun h i j hij => (entry_zero ρ x i j).mpr (h i j hij)⟩
  · intro x
    rw [hM]
    change x ∈ (Dynamic.centralizer χ).carrier (T₀) ↔ _
    rw [Dynamic.centralizer_eq_comap_of_isClosedSubgroup χ ρ hc, SubgroupFunctor.mem_comap, hχ,
      GeneralLinear.centralizer_diagonalCocharacter, GeneralLinear.mem_blockLevi]
    simp only [Pi.neg_apply, ne_eq, neg_inj]
    constructor
    · intro h i j hn
      by_contra he
      exact hn ((entry_zero ρ x i j).mp (h i j he))
    · intro h i j he
      apply (entry_zero ρ x i j).mpr
      by_contra hn
      exact he (h i j hn)
  · intro x
    rw [hU, ← strict_iff]
    change x ∈ (Dynamic.unipotent χ).carrier (T₀) ↔ _
    rw [Dynamic.unipotent_eq_comap_of_isClosedSubgroup χ ρ hc, SubgroupFunctor.mem_comap, hχ,
      GeneralLinear.unipotent_diagonalCocharacter, GeneralLinear.mem_blockUnipotent]
    simp only [Pi.neg_apply, neg_le_neg_iff]
    constructor
    · intro h i j hn
      exact lt_of_not_ge fun he => hn ((entry_one ρ x i j).mp (h i j he))
    · intro h i j he
      apply (entry_one ρ x i j).mpr
      by_contra hn
      exact (h i j hn).not_ge he

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed

open CategoryTheory AlgebraicGeometry MeasureTheory Filter _root_.Topology
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open BlockOrders

universe u v w z
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {b : ℕ+} {k N : ℕ}
  {labels : Fin N → Coordinate b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]

theorem blocks (D : Frame B) (hG : IsConnectedReductive G) (π : SmoothRep.{0,u,v} ℂ (rationalPoints M))
    (C : FlagCompact G) {s : Fin N → ℤ} (r : FlagRanks labels s) :
    BlockOrders.Blocks ρ.rationalMatrix ((D.node hG π r).series C).D s := by
  let χ := CommGroupScheme.groupHom (B.direction r) ≫ a ≫ j
  let Z := B.model hG r
  let T := B.presentation hG r
  have := hG.connectedSpace
  have : Smooth (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).X.hom :=
    GeneralLinear.smoothStatement (Fin N) _
  have hc : IsClosedSubgroup ρ := HomImage.isClosedSubgroup_of_mono ρ
  refine blocks_of_dynamic _ s χ hc (B.diagonal_direction r) ?_ ?_ ?_
  · change (SubgroupFunctor.range Z.p).rationalPoints = _
    rw [Z.parabolic_rep.2]
  · change (SubgroupFunctor.range (Z.l ≫ Z.p)).rationalPoints = _
    rw [Z.comp, (B.centralizer hG r).2]
  · change (SubgroupFunctor.range (T.radicalHom ≫ Z.p)).rationalPoints = _
    rw [Dynamic.range_comp_radical_eq_unipotent_of_reductive_centralizer χ Z.parabolic_rep
      (B.centralizer hG r) Z.levi.isConnectedReductive T.leviSubgroup_isGeometricUnipotentRadical_radicalHom]

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open BlockOrders

universe u v w z
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {X : StarFactors.{z}} {k N : ℕ}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)
  (J : H.diagram.upper.Images e)
  [MeasurableSpace J.I.D.N] [BorelSpace J.I.D.N]
  (ν : Measure J.I.D.N) [ν.IsHaarMeasure]
  (ψ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
  {d : ℕ} (τ : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
  (inv : rationalPoints G → InversionFields X.ψF)

local notation "Y" => H.diagram
local notation "x₀" => exponent labels e
local notation "a₀" => wings labels

/-- The refined flag and both support tests are determined by the frame.
The outer series is identified with the dynamic flag of the wing cocharacter. -/
def rationalComparison
    (hP : J.I.D.P = (Dynamic.parabolic (B.scale e 0 1)).rationalPoints)
    (hM : J.I.D.M = (Dynamic.centralizer (B.scale e 0 1)).rationalPoints)
    (hU : J.I.D.N = (Dynamic.unipotent (B.scale e 0 1)).rationalPoints)
    (hw : J.w.rep = D.g)
    (R : Subring F) (hK : ∀ x, x ∈ C.K ↔ integralEntries R (ρ.rationalMatrix x) ∧ integralEntries R (ρ.rationalMatrix x⁻¹))
    (hb : ν {u : J.I.D.N | D.g⁻¹ * (u : rationalPoints G) * D.g ∈ C.K} = H.base.mass)
    (same : ∀ v, J.left.value v = J.right.value v)
    (clear : J.I.ClearedValues (J.I.translate J.w) J.maximal)
    (reg : J.I.RegularMap (J.I.translate J.w) J.maximal) (x : ℂ)
    (initial : ∀ᶠ s in 𝓝 x,
      let α := X.maximalMultiplier ψ τ (inv D.g) s
      let β := X.refinedMultiplier ψ τ (inv D.g) s
      let z := (Y).P₀.χ (exponents X.b e s)
      α ≠ 0 → β ≠ 0 → z ∈ (Y).bottom.Ω ∧ H.base.num.val z / H.base.den.val z = β ∧
        ∃ I : StandardIntegral J.w (J.I.twisted s), I.OrbitMass C.K H.base.mass ∧
          ∀ f, (J.maximal s f).1.1 1 = α • (I.weyl f).1.1 1) :
    UpperSeries.Images.Comparison.{u,v,z,v,v} X J := by
  have := hG.connectedSpace
  have : Smooth (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).X.hom :=
    GeneralLinear.smoothStatement (Fin N) _
  have hc : IsClosedSubgroup ρ := HomImage.isClosedSubgroup_of_mono ρ
  exact H.blockComparison J ν ψ τ inv ρ.rationalMatrix ρ.rationalMatrix_injective
    (blocks_of_dynamic _ _ _ hc (B.diagonal_wings e) hP hM hU)
    (D.blocks hG π C (FlagRanks.Pair.bottom labels e pos inj).source)
    hw (fun i l h => (D.support e i l h).1) (fun i l h => (D.support_inv e i l h).1)
      (fun i l h => (D.support e i l h).2) (fun i l h => (D.support_inv e i l h).2)
    R hK hb same clear reg x initial

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
