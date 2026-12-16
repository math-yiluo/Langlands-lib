import Langlands.Representation.Hecke.UnitarySpecialCompact
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.LocalField.FiniteExtension

/-! # The split uniformizer and the two diagonal representatives -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.Cartan Langlands.BruhatTits.SpecialCompact
open Langlands.Plancherel.RenardCartan

namespace Langlands.Hecke.UnitaryCongruence

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {E : Type u} [NontriviallyNormedField E] [Algebra F E]

local instance : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
local notation "X" => Spec (CommRingCat.of F)
local notation "S" => Gm X
local notation "π" => SplitTorusValuation.uniformizerUnit F
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap F E))
local notation "τ" => MulEquiv.symm (Gm.affinePointsEquiv (𝟙 X))

variable {i : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem gmChamber (hr : relativeRoots i = {Gm.powerHom X 2, Gm.powerHom X (-2)}) :
    Chamber i (𝟙 S) (Gm.powerHom X 2) := by
  constructor
  · rw [hr, Gm.powerHom_apply, Gm.powerHom_apply, neg_smul]
  · rw [latticePairing_apply, Category.id_comp, Gm.powerHom_apply, gmEndEquiv_zsmul_id]

/-- The split torus acts by the scalar and its reciprocal in these coordinates. -/
def SplitDiagonal (i : (S).toGrp ⟶ G) (P : Plane E (rationalPoints G)) : Prop :=
  ∀ t : Fˣ, P.M (rationalPoints.map i (τ t)) =
    !![algebraMap F E (t : F),0;0,(algebraMap F E (t : F))⁻¹]

omit [IsAffineHom G.X.hom] in
theorem splitSection {P : Plane E (rationalPoints G)} (hs : SplitDiagonal i P)
    (hfix : ∀ t : F, P.σ (algebraMap F E t) = algebraMap F E t)
    (hπ : ‖algebraMap F E (π : F)‖ < 1)
    (ζ : cocharacterLattice S) (hζ : 0 ≤ latticePairing S (Gm.powerHom X 2) ζ) :
    ∃ t : E, P.σ t = t ∧ ‖t‖ ≤ 1 ∧ t ≠ 0 ∧ P.M (rationalPoints.map i
        (CocharacterUniformizer.latticeSection F S (.ofAdd ζ))) = !![t,0;0,t⁻¹] := by
  rw [latticePairing_apply, gmEndEquiv_comp, Gm.powerHom_apply, gmEndEquiv_zsmul_id] at hζ
  have h : 0 ≤ gmEndEquiv F ζ := by omega
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le h
  have he : ζ = n • (𝟙 S) := by
    rw [eq_gmEndEquiv_zsmul F ζ, hn, natCast_zsmul]
  have hid : CocharacterUniformizer.latticeSection F S (.ofAdd (𝟙 S)) = τ π := by
    change τ π ≫ (CommGroupScheme.groupHom (𝟙 S)).hom.hom = _
    exact Category.comp_id _
  have hsect : CocharacterUniformizer.latticeSection F S (.ofAdd ζ) = τ (π^n) := by
    rw [he, ofAdd_nsmul, map_pow, hid, map_pow]
  rw [hsect, hs]
  refine ⟨_,hfix _,?_,by simp [LocalField.uniformizer_ne_zero],rfl⟩
  · rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hπ.le

variable [IsUltrametricDist E]

/-- The two-representative calculation used for a diagonal quadratic centralizer. -/
def TwoRepresentatives (Z : CentralizerDatum i) (w : Eˣ) : Prop :=
  letI : IsClosedImmersion Z.j.hom.hom.left := Z.isClosedSubgroup
  letI : IsAffine Z.Z.X.left := isAffine_of_isAffineHom Z.j.hom.hom.left
  letI : TopologicalSpace (rationalPoints Z.Z) := rationalPointTopology F Z.Z.X
  ∀ e : Eˣ ≃* rationalPoints Z.Z, Continuous e →
    (∀ t : Fˣ, e (ι t) = rationalPoints.map Z.s (τ t)) →
    let dom := dominantCentralizer i (𝟙 S) Z.s Z.bijective
    IsChamberCompatibleTransversal Z.s (positiveRelativeRoots i (𝟙 S)) dom {1,e w} ∧
    (C0 S Z.s : Set _) ∩ dom = Set.range fun n : ℕ => e (ι (π^n))

set_option maxHeartbeats 1200000 in
theorem escaping_of_two (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (C : Chamber i (𝟙 S) (Gm.powerHom X 2)) (P : Plane E (rationalPoints G))
    (R : P.Realized (standardLeviPoints i (𝟙 S) ∅) (standardUnipotentPoints i (𝟙 S) ∅)
      (standardOppositeUnipotentPoints i (𝟙 S) ∅))
    (hσ : Function.Involutive P.σ) (hs : SplitDiagonal i P)
    (hπ : ‖algebraMap F E (π : F)‖ < 1)
    {w : Eˣ} (hw : ‖(2 : E)‖ < ‖(w : E) * P.σ w‖) (hw' : ‖(w : E) * P.σ w‖ < 1)
    (Z : CentralizerDatum i) (ht : TwoRepresentatives Z w) : Escaping (𝟙 S) P Z := by
  let : IsClosedImmersion Z.j.hom.hom.left := Z.isClosedSubgroup
  let : IsAffine Z.Z.X.left := isAffine_of_isAffineHom Z.j.hom.hom.left
  let : TopologicalSpace (rationalPoints Z.Z) := rationalPointTopology F Z.Z.X
  let j := rationalPoints.map Z.j
  have hj : IsEmbedding j := isEmbedding_rationalPointMap F Z.j.hom.hom
  have hD : j.range = standardLeviPoints i (𝟙 S) ∅ := by
    rw [standardLeviPoints, standardLevi_empty_eq_torusCentralizer_of_generic i _ hG hi C.generic]
    exact (SubgroupFunctor.rationalPoints_eq_range Z.isRepresentedBy).symm
  let e := R.diagonalEquiv j hD hj.injective hσ
  have hm (x : Eˣ) : P.M (j (e x)) = !![(x : E),0;0,(P.σ (x : E))⁻¹] :=
    R.diagonalEquiv_matrix j hD hj.injective hσ x
  have hcomp (t : Fˣ) : j (rationalPoints.map Z.s (τ t)) = rationalPoints.map i (τ t) := by
    change rationalPoints.map (Z.s ≫ Z.j) (τ t) = _
    rw [Z.comp_eq]
  have hes (t : Fˣ) : e (ι t) = rationalPoints.map Z.s (τ t) := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    apply Units.ext
    change algebraMap F E (t : F) = P.M (j (rationalPoints.map Z.s (τ t))) 0 0
    rw [hcomp, hs]
    rfl
  obtain ⟨hT,hr⟩ := ht e (R.continuous_diagonalEquiv j hD hj.injective hσ hj) hes
  have he (n : ℕ) : P.M (j (e (ι (π^n)))) =
      !![(algebraMap F E (π : F))^n,0;0,((algebraMap F E (π : F))^n)⁻¹] := by
    rw [hes, hcomp, hs, Units.val_pow_eq_pow_val, map_pow]
  refine ⟨{1,e w},hT,by simp,?_⟩
  rw [hr]
  have h1 : 1 ∈ Set.range (fun n : ℕ => e (ι (π^n))) := ⟨0,by simp⟩
  refine R.escape ?_ hw hw' ?_ (by simp [LocalField.uniformizer_ne_zero]) hπ ?_
  · rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    change P.M (j (e (ι (π^n)))) 0 1 = 0 ∧ ‖P.M (j (e (ι (π^n)))) 0 0‖ ≤ 1
    rw [he]
    exact ⟨rfl, by simpa using pow_le_one₀ (norm_nonneg _) hπ.le (n := n)⟩
  · refine ⟨_,⟨e w,?_,rfl⟩,hm w⟩
    exact ⟨1,h1,e w,by simp,one_mul _⟩
  · intro n
    exact ⟨_,⟨_,⟨_,⟨n,rfl⟩,1,by simp,mul_one _⟩,rfl⟩,he n⟩

end Langlands.Hecke.UnitaryCongruence
