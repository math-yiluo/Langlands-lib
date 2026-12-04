import Langlands.Geometry.Building.KPMoyPrasadAdditiveRootComparison
import Langlands.Geometry.Building.KPMoyPrasadUnitaryCongruence

/-! # The specified Moy–Prasad comparison on every unramified root block -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

namespace Langlands.Geometry.Building

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- The canonical unitary block model at the starting depth `r - n` of a congruence
presentation, with its integral-point image and its congruence representatives, stated over
the integer ring of the unramified base field. -/
private theorem exists_unitaryCongruenceModel {a : B.IndivisibleRoot} {r s : ℝ≥0}
    (ha : 2 • a.1.val ∈ relativeRoots B.i)
    (Q : ValuedUnitaryHeisenbergCoordinates B a.1) (hQ : Q.IsMoyPrasadChart)
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    (D : B.MoyPrasadRootCongruenceData x a r s j)
    [IsAffineHom Q.coords.weilGroup.X.hom] :
    ∃ P : IntegralModel O K Q.coords.weilGroup, ∃ hP : P.IsSmooth,
      (P.integralPoints.map (rationalPoints.map Q.weilInclusion) : Set (rationalPoints H)) =
        B.apartment.filtrationBlock x (fun _ => (r : ℝ) - (D.n : ℕ)) a.1 ∧
      ∀ g : P.congruenceSubgroupAt D.n, ∃ Z : P.lieLatticeAt D.n,
        P.congruenceLieHom hP (congruenceLevel_le_double D.n) (congruenceDoubleLevel_bound D.n) g =
          Multiplicative.ofAdd (Submodule.Quotient.mk Z) ∧
        GenericLie.map O Q.weilInclusion Z =
          Q.moyPrasadLieValue hQ (Q.coords.pointsEquiv g.val) :=
  Q.exists_blockModel_congruence_representative hQ ha
    (MaximalUnramified.valuationSubring_eq F) x ((r : ℝ) - (D.n : ℕ)) D.n

/-- A smooth model of the restricted unitary group with the source integral-point image of a
congruence presentation, whose congruence comparison has the corrected unitary values as
representatives, verifies the square of that presentation for any comparison taking the
corrected unitary values. -/
private theorem rootComparison_congruent_of_model {a : B.IndivisibleRoot} {r s : ℝ≥0}
    (Q : ValuedUnitaryHeisenbergCoordinates B a.1) (hQ : Q.IsMoyPrasadChart)
    (φ : B.MoyPrasadRootHom hT x a r s)
    (hφ : ∀ (p : SU3Root.rationalParameters Q.coords.base Q.coords.extension)
      (g : B.rootBlockSubgroup x r a.1),
      (g : rationalPoints H) = rationalPoints.map Q.coords.inclusion (Q.parameterPoint p) →
      ∃ X : B.moyPrasadRootBlockLie hT x a r,
        (X : GenericLie O H) = Q.moyPrasadLieValue hQ p ∧
        φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X))
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    (hj : (subgroup B.i a.1).IsRepresentedBy j)
    (D : B.MoyPrasadRootCongruenceData x a r s j)
    [IsAffineHom Q.coords.weilGroup.X.hom]
    (P : IntegralModel O K Q.coords.weilGroup) (hP : P.IsSmooth)
    (hpts : (P.integralPoints.map (rationalPoints.map Q.weilInclusion) : Set (rationalPoints H)) =
        B.apartment.filtrationBlock x (fun _ => (r : ℝ) - (D.n : ℕ)) a.1)
    (hrep : ∀ g : P.congruenceSubgroupAt D.n, ∃ Z : P.lieLatticeAt D.n,
        P.congruenceLieHom hP (congruenceLevel_le_double D.n) (congruenceDoubleLevel_bound D.n) g =
          Multiplicative.ofAdd (Submodule.Quotient.mk Z) ∧
        GenericLie.map O Q.weilInclusion Z =
          Q.moyPrasadLieValue hQ (Q.coords.pointsEquiv g.val)) :
    MoyPrasadHom.Commutes (rationalPoints.map j) (GenericLie.map O j).toAddMonoidHom
      (D.hom B x) φ := by
  have hpts' : P.integralPoints.map (rationalPoints.map Q.weilInclusion) =
      D.source.integralPoints.map (rationalPoints.map j) :=
    SetLike.coe_injective (hpts.trans D.source_points.symm)
  apply D.commutes_of_model_evaluation B hT x hj Q.isRootSubgroup_weilInclusion P hP hpts' φ
  intro g g' hg
  have hg' : (g' : rationalPoints H) =
      rationalPoints.map Q.coords.inclusion (Q.parameterPoint (Q.coords.pointsEquiv g.val)) := by
    with_reducible exact hg.trans (congrArg (rationalPoints.map Q.weilInclusion)
      (Q.coords.pointsEquiv.symm_apply_apply g.val).symm)
  have hYg := hφ _ g' hg'
  obtain ⟨Y, hY, hvalue⟩ := hYg
  have hXg := hrep g
  obtain ⟨X, hX, hX'⟩ := hXg
  exact ⟨X, Y, hY.trans hX'.symm, hX, hvalue⟩

/-- A comparison taking the corrected unitary values of a Moy–Prasad chart verifies the square
of every congruence presentation. -/
private theorem rootComparison_congruent_of_chart {a : B.IndivisibleRoot} {r s : ℝ≥0}
    (ha : 2 • a.1.val ∈ relativeRoots B.i)
    (Q : ValuedUnitaryHeisenbergCoordinates B a.1) (hQ : Q.IsMoyPrasadChart)
    (φ : B.MoyPrasadRootHom hT x a r s)
    (hφ : ∀ (p : SU3Root.rationalParameters Q.coords.base Q.coords.extension)
      (g : B.rootBlockSubgroup x r a.1),
      (g : rationalPoints H) = rationalPoints.map Q.coords.inclusion (Q.parameterPoint p) →
      ∃ X : B.moyPrasadRootBlockLie hT x a r,
        (X : GenericLie O H) = Q.moyPrasadLieValue hQ p ∧
        φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X))
    {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {j : U ⟶ H}
    (hj : (subgroup B.i a.1).IsRepresentedBy j) (D : B.MoyPrasadRootCongruenceData x a r s j) :
    MoyPrasadHom.Commutes (rationalPoints.map j) (GenericLie.map O j).toAddMonoidHom
      (D.hom B x) φ := by
  let : IsAffineHom Q.coords.weilGroup.X.hom := (Q.coords.blockModel x 0).generic_isAffineHom
  have hmodel := B.exists_unitaryCongruenceModel x ha Q hQ D
  obtain ⟨P, hP, hpts, hrep⟩ := hmodel
  exact B.rootComparison_congruent_of_model hT x Q hQ φ hφ hj D P hP hpts hrep

/-- Every point of a multipliable root block is the image of the parameter point of a unitary
parameter. -/
private theorem exists_parameterPoint_of_mem {a : B.IndivisibleRoot}
    (ha : 2 • a.1.val ∈ relativeRoots B.i)
    (Q : ValuedUnitaryHeisenbergCoordinates B a.1) (hQ : Q.IsMoyPrasadChart) (r : ℝ≥0)
    (g : B.rootBlockSubgroup x r a.1) :
    ∃ p : SU3Root.rationalParameters Q.coords.base Q.coords.extension,
      (g : rationalPoints H) = rationalPoints.map Q.coords.inclusion (Q.parameterPoint p) := by
  have hp := (B.mem_rootBlockSubgroup_iff_of_points x r a.1 _
    (Q.coords.blockModel_integralPoints_map hQ.1 ha x r) _).1 g.property
  have hz := (Set.ext_iff.mp (Q.coords.blockModel_integralPoints_map hQ.1 ha x r) _).2 hp
  obtain ⟨z, -, hz⟩ := hz
  refine ⟨Q.coords.pointsEquiv z, ?_⟩
  with_reducible exact hz.symm.trans (congrArg (rationalPoints.map Q.coords.inclusion)
    (Q.coords.pointsEquiv.symm_apply_apply z).symm)

/-- In the multipliable case, the two intrinsic Lie coordinates induce the specified
comparison for every congruence presentation and every unitary chart, and the comparison sends
a product `v w` to the class of `θ_V(v) + θ_W(w)`. -/
private theorem exists_moyPrasadRootHom_of_multipliable_aux (a : B.IndivisibleRoot)
    (ha : 2 • a.1.val ∈ relativeRoots B.i) (r s : ℝ≥0) (hrs : r ≤ s) (hs : s ≤ 2 * r) :
    ∃ θV : rationalPoints H → GenericLie O H, IsBlockVectorLie B.i a.1.val O θV ∧
      ∃ φ : B.MoyPrasadRootHom hT x a r s,
        (B.IsMoyPrasadRootHom hT x a φ ∧ Function.Surjective φ ∧
          φ.ker = (B.rootBlockSubgroup x s a.1).subgroupOf (B.rootBlockSubgroup x r a.1) ∧
          ∀ ψ : B.MoyPrasadRootHom hT x a r s, B.IsMoyPrasadRootHom hT x a ψ → ψ = φ) ∧
        ∀ (g : B.rootBlockSubgroup x r a.1) (v : rationalPoints H)
          (_ : v ∈ B.filtration x a.1.val r) (w : rationalPoints H)
          (_ : w ∈ B.filtration x (2 • a.1.val) r) (_ : v * w = (g : rationalPoints H))
          (hX : θV v + B.moyPrasadDoubleVectorLie a w ∈ B.moyPrasadRootBlockLie hT x a r),
          φ g = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩) := by
  obtain ⟨Q, hQ⟩ := exists_moyPrasadUnitaryChart B a ha
  have hon := B.exists_moyPrasadRootHom_on_products hT x a ha r s hrs hs Q.coords hQ.1
  obtain ⟨θV, hV, hL, φ, hsurj, hker, hφ⟩ := hon
  have hc (Q' : ValuedUnitaryHeisenbergCoordinates B a.1) (hQ' : Q'.IsMoyPrasadChart)
      (p : SU3Root.rationalParameters Q'.coords.base Q'.coords.extension)
      (g : B.rootBlockSubgroup x r a.1)
      (hg : (g : rationalPoints H) = rationalPoints.map Q'.coords.inclusion (Q'.parameterPoint p)) :
      ∃ X : B.moyPrasadRootBlockLie hT x a r,
        (X : GenericLie O H) = Q'.moyPrasadLieValue hQ' p ∧
        φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) := by
    have hp := (B.mem_rootBlockSubgroup_iff_of_points x r a.1 _
      (Q'.coords.blockModel_integralPoints_map hQ'.1 ha x r) _).1 g.property
    rw [hg] at hp
    have hvw := Q'.moyPrasadLieValue_eq_sum hQ' ha x r θV hV p hp
    obtain ⟨v, hv, w, hw, hprod, hsum⟩ := hvw
    exact ⟨⟨_, hL v hv w hw⟩, hsum, hφ g v hv w hw (hprod.trans hg.symm) (hL v hv w hw)⟩
  refine ⟨θV, hV, φ, ⟨⟨?_, fun _ => hc⟩, hsurj, hker, ?_⟩,
    fun g v hv w hw hvw hX => hφ g v hv w hw hvw hX⟩
  · intro U _ j hj D
    exact ⟨(D.lie_images B hT x hj).1, (D.lie_images B hT x hj).2,
      B.rootComparison_congruent_of_chart hT x ha Q hQ φ (hc Q hQ) hj D⟩
  · intro ψ hψ
    apply MonoidHom.ext
    intro g
    have hpg := B.exists_parameterPoint_of_mem x ha Q hQ r g
    obtain ⟨p, hg⟩ := hpg
    have hYg := hψ.2 ha Q hQ p g hg
    obtain ⟨Y, hY, hy⟩ := hYg
    have hXg := hc Q hQ p g hg
    obtain ⟨X, hX, hx⟩ := hXg
    rw [hy, hx, show Y = X from Subtype.ext (hY.trans hX.symm)]

/-- In the multipliable case, the two intrinsic Lie coordinates induce the specified
comparison for every congruence presentation and every unitary chart. -/
theorem exists_moyPrasadRootHom_of_multipliable (a : B.IndivisibleRoot)
    (ha : 2 • a.1.val ∈ relativeRoots B.i) (r s : ℝ≥0) (hrs : r ≤ s) (hs : s ≤ 2 * r) :
    ∃ φ : B.MoyPrasadRootHom hT x a r s,
      B.IsMoyPrasadRootHom hT x a φ ∧ Function.Surjective φ ∧
      φ.ker = (B.rootBlockSubgroup x s a.1).subgroupOf (B.rootBlockSubgroup x r a.1) ∧
      ∀ ψ : B.MoyPrasadRootHom hT x a r s, B.IsMoyPrasadRootHom hT x a ψ → ψ = φ := by
  have h := B.exists_moyPrasadRootHom_of_multipliable_aux hT x a ha r s hrs hs
  obtain ⟨-, -, φ, hφ, -⟩ := h
  exact ⟨φ, hφ⟩

/-- **The value formula in the multipliable case.** For `0 < r ≤ s ≤ 2r` and a multipliable
indivisible root `a`, there is a block vector coordinate `θ_V` such that every comparison with
the specified property sends a product `v w`, with `v` in the depth-`r` filtration of `a` and
`w` in the depth-`r` filtration of `2a`, to the class of `θ_V(v) + θ_W(w)`, where `θ_W` is the
doubled-root vector coordinate. -/
theorem moyPrasadRootHom_apply_of_multipliable (a : B.IndivisibleRoot)
    (ha : 2 • a.1.val ∈ relativeRoots B.i) {r s : ℝ≥0} (hrs : r ≤ s) (hs : s ≤ 2 * r)
    {ρ : B.MoyPrasadRootHom hT x a r s} (hρ : B.IsMoyPrasadRootHom hT x a ρ) :
    ∃ θV : rationalPoints H → GenericLie O H, IsBlockVectorLie B.i a.1.val O θV ∧
      ∀ (g : B.rootBlockSubgroup x r a.1) (v : rationalPoints H)
        (_ : v ∈ B.filtration x a.1.val r) (w : rationalPoints H)
        (_ : w ∈ B.filtration x (2 • a.1.val) r) (_ : v * w = (g : rationalPoints H))
        (hX : θV v + B.moyPrasadDoubleVectorLie a w ∈ B.moyPrasadRootBlockLie hT x a r),
        ρ g = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩) := by
  have h := B.exists_moyPrasadRootHom_of_multipliable_aux hT x a ha r s hrs hs
  obtain ⟨θV, hV, φ, ⟨-, -, -, huniq⟩, hφ⟩ := h
  refine ⟨θV, hV, fun g v hv w hw hvw hX => ?_⟩
  rw [huniq ρ hρ]
  exact hφ g v hv w hw hvw hX

end MaximalUnramified.BuildingData

/-- The specified comparison on every indivisible unramified Moy–Prasad root block
is uniquely determined, is surjective, and has the depth-`s` block as its kernel. -/
theorem unramifiedMoyPrasadRootComparison : UnramifiedMoyPrasadRootComparisonStatement.{u} := by
  intro F _ _ _ _ H _ B hT x r s _ hrs hs a
  by_cases ha : 2 • a.1.val ∈ relativeRoots B.i
  · exact B.exists_moyPrasadRootHom_of_multipliable hT x a ha r s hrs hs
  · exact B.exists_moyPrasadRootHom_of_nonmultipliable hT x a ha r s

end Langlands.Geometry.Building
