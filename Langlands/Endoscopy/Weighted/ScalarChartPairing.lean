import Langlands.Endoscopy.Weighted.ScalarChartPoints
import Langlands.Endoscopy.Weighted.ScalarGeometricMatch
import Langlands.Endoscopy.Weighted.OrdinaryChart
import Langlands.LocalField.ValuativeInfinite

/-! # Integral pairings in aligned torus charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open GroupScheme.StarActionFiniteStage GroupScheme.TorusPointsTensorGalois
open Nonstandard Langlands.Ngo.Nonstandard GeometricLie ScalarTorusCup
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000

namespace ScalarPoints

private theorem tower_character {S B R Q : Scheme.{u}} (b : B ⟶ S) (q : Q ⟶ B)
    (s : R ⟶ S) (r : Q ⟶ R) (h : r ≫ s = q ≫ b) (k : Q ⟶ S) (e : q ≫ b = k)
    (V : CommGroupScheme S) (W : CommGroupScheme B)
    (d : (CommGroupScheme.baseChange b).obj V ≅ W)
    (χ : characterLattice ((CommGroupScheme.baseChange s).obj V)) :
    (CommGroupScheme.baseChange q).map d.inv ≫ (towerIso b q V).inv ≫
      towerCharacterOf s r V (q ≫ b) h χ =
    characterLattice.congr (towerIsoOf b q V k e ≪≫ (CommGroupScheme.baseChange q).mapIso d)
      (towerCharacterOf s r V k (h.trans e) χ) := by
  subst k
  rw [characterLattice.congr_apply]
  simp only [towerIsoOf, eqToIso_refl, Iso.refl_trans, Iso.trans_inv, Functor.mapIso_inv,
    Category.assoc]

variable {F E K L : Type u} [Field F] [Field E] [Field K] [Field L]
    [Algebra F E] [Algebra F K] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    [Algebra K L] [IsScalarTower F K L]
    {V : CommGroupScheme (Spec (CommRingCat.of F))}
    {W : CommGroupScheme (Spec (CommRingCat.of E))}

local notation "b" => algebraBaseMap F E
local notation "s" => algebraBaseMap F K
local notation "q" => algebraBaseMap E L
local notation "r" => algebraBaseMap K L

/-- Scalar extension of a reference torus preserves its integral pairing in
coordinates defined by the two competing towers. -/
theorem geometric_pairing (d : baseChanged F E V ≅ W) (h : r ≫ s = q ≫ b)
    (χ : characterLattice (baseChanged F K V)) (ν : cocharacterLattice (baseChanged F K V)) :
    latticePairing (baseChanged E L W) ((CommGroupScheme.baseChange q).map d.inv ≫
        (towerIso b q V).inv ≫ towerCharacterOf s r V (q ≫ b) h χ)
      (geometricCocharacter L d ν) = latticePairing (baseChanged F K V) χ ν := by
  rw [tower_character b q s r h (algebraBaseMap F L)
    (Lie.algebraBaseMap_tower (k := F) (K := E) (L := L)) V W d χ]
  exact (latticePairing_congr (factor d L) _ (cocharacterLattice.towerExtension F K L V ν)).trans
    (cocharacterLattice.pairing_towerExtension F K L V χ ν)

end ScalarPoints

variable {F E : Type u} [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient E Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S} {C' : LocalLevi π' ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D}
    {U : LocalLieFamily C e} {U' : LocalLieFamily C' e}
    {b : RegularParameter π ρ S} {b' : RegularParameter π' ρ S}
    {X : ToralPoint D (SeparableClosure F)} {Y : ToralPoint D (SeparableClosure E)}

local notation "Ω" => SeparableClosure F
local notation "L" => SeparableClosure E

variable [Algebra F E] [Algebra F (SeparableClosure E)] [IsScalarTower F E (SeparableClosure E)]
    {H : LeviExtension C.i C'.i} (A : TorusAlignment C C' H)
    (j : SeparableClosure F ≃ₐ[F] SeparableClosure E)

local notation "s₁" => algebraBaseMap F Ω
local notation "s₂" => algebraBaseMap E L
local notation "f" => algebraBaseMap F E

/-- A pinned weight evaluates on the transported cocharacter as before extension. -/
theorem TorusAlignment.weight_pairing [Algebra Ω L] [IsScalarTower F Ω L]
    (hj : A.sep = algebraBaseMap Ω L) (x : D.X)
    (ν : cocharacterLattice (baseChanged F Ω C.P.torus)) :
    latticePairing _ (C'.L.weight x) (ScalarPoints.geometricCocharacter L A.torus ν) =
      latticePairing _ (C.L.weight x) ν := by
  have h : ∀ r : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of Ω), r = algebraBaseMap Ω L →
      ∀ ht : r ≫ s₁ = s₂ ≫ f,
      latticePairing (baseChanged E L C'.P.torus) ((CommGroupScheme.baseChange s₂).map A.torus.inv ≫
          (towerIso f s₂ C.P.torus).inv ≫ towerCharacterOf s₁ r C.P.torus (s₂ ≫ f) ht (C.L.weight x))
        (ScalarPoints.geometricCocharacter L A.torus ν) = latticePairing _ (C.L.weight x) ν := by
    rintro _ rfl ht
    exact ScalarPoints.geometric_pairing A.torus ht (C.L.weight x) ν
  rw [A.weight]
  exact h A.sep hj A.tower

open LocalLieFamily

variable (B : OrdinaryChart U b X) (B' : OrdinaryChart U' b' Y)

/-- Coordinates of cocharacters from an intermediate field, obtained by
extending to the separable closure and using the dual ordinary chart. -/
def LocalLieFamily.OrdinaryChart.fieldCoordinates (P : Type u) [Field P]
    [Algebra F P] [Algebra P Ω] [IsScalarTower F P Ω] :
    cocharacterLattice (baseChanged F P B.T) →+ D.Y :=
  B.cocharacters.symm.toAddMonoidHom.comp (cocharacterLattice.towerExtension F P Ω B.T)

theorem LocalLieFamily.OrdinaryChart.weight_pairing (x : D.X)
    (ν : cocharacterLattice (baseChanged F Ω B.T)) :
    latticePairing _ (C.L.weight x) (cocharacterLattice.congr B.c ν) =
      latticePairing _ (B.characters x) ν := by
  change _ = latticePairing _ (B.c.hom ≫ C.L.weight x) ν
  rw [latticePairing_apply, latticePairing_apply, cocharacterLattice.congr_apply, Category.assoc]

theorem TorusAlignment.chart_adjoint (hj : A.sep = Spec.map (CommRingCat.ofHom j.toRingEquiv.toRingHom))
    (hY : ∀ x, j (X x) = Y x) :
    ScalarPoints.transport j H.levi.hom B.g • (extend L C'.M (scalarLie H.levi (U.y b))).val =
      B'.g • (extend L C'.M (U'.y b')).val := by
  have ha := ScalarPoints.adjoint j H.levi.hom B.g (extend Ω C.M (U.y b)).val
  change _ = Additive.ofMul (scalarTangent H.levi.hom j.toAlgHom
    (adjoint C.M Ω B.g (extend Ω C.M (U.y b)).val).toMul) at ha
  rw [scalarTangent.rational, B.hg] at ha
  change _ = Additive.ofMul (scalarTangent H.levi.hom j.toAlgHom
    (Lie.targetMap C.P.inclusion Ω (C.pinnedTangent B.z))) at ha
  rw [scalarTangent.target j.toAlgHom H.levi.hom (CommGroupScheme.groupHom A.torus.hom)
    C.P.inclusion C'.P.inclusion A.inclusion, A.pinnedTangent j hj B.z B'.z B.hz B'.hz hY] at ha
  exact ha.trans B'.hg.symm

variable {P : Type u} [Field P] [Algebra F P] [Algebra E P] [IsScalarTower F E P]
    [Algebra P (SeparableClosure F)] [IsScalarTower F P (SeparableClosure F)]
    [Algebra P (SeparableClosure E)] [IsScalarTower E P (SeparableClosure E)]
    (a : baseChanged F E B.T ≅ B'.T) (n : rationalPoints C'.M)
    (ha : groupMap a ≫ B'.j = (GroupScheme.baseChange (algebraBaseMap F E)).map B.j ≫
      (conjugated H.levi n).hom)
    (hy : n • scalarLie H.levi (U.y b) = U'.y b')
    (hj : A.sep = Spec.map (CommRingCat.ofHom j.toRingEquiv.toRingHom))
    (hY : ∀ x, j (X x) = Y x)

include ha hy hj hY in
/-- A square identifying centralizers over the upper field preserves all the
integral coordinates of cocharacters defined over a common splitting field. -/
theorem TorusAlignment.chart_pairing (hjP : ∀ z : P, j (algebraMap P Ω z) = algebraMap P L z)
    (ν : cocharacterLattice (baseChanged F P B.T)) (x : D.X) :
    latticePairing _ (B.characters x) (cocharacterLattice.towerExtension F P Ω B.T ν) =
      latticePairing _ (B'.characters x) (cocharacterLattice.towerExtension E P L B'.T
        (cocharacterLattice.congr (factor a P) ν)) := by
  let : Algebra Ω L := j.toAlgHom.toRingHom.toAlgebra
  let : IsScalarTower F Ω L := IsScalarTower.of_algHom j.toAlgHom
  have : IsAffine C'.P.torus.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _
    ⟨L, inferInstance, inferInstance, C'.P.isSplitTorus⟩
  have : IsAffine C'.M.X.left := isAffine_of_isAffineHom C'.M.X.hom
  have : Flat (algebraBaseMap E L) := (fieldExtension_fpqc E L).2.1
  have : Surjective (algebraBaseMap E L) := (fieldExtension_fpqc E L).1
  have hi : IsClosedSubgroup C'.P.inclusion :=
    IsClosedSubgroup.of_baseChange_of_isAffine (algebraBaseMap E L) C'.P.isMaximalTorus.2.1
  have : Mono C'.P.inclusion.hom.hom := hi.mono_overHom
  have : Infinite F := Langlands.LocalField.infinite_of_isNonarchimedeanLocalField F
  have : Infinite P := Infinite.of_injective (algebraMap F P) (algebraMap F P).injective
  refine (B.weight_pairing x _).symm.trans ?_
  refine (A.weight_pairing hj x _).symm.trans ?_
  refine Eq.trans ?_ (B'.weight_pairing x _)
  exact ScalarPoints.chart_pairing (F := F) (E := E) (K := Ω) (P := P)
    (T := B.T) (U := B'.T) (V := C.P.torus) (W := C'.P.torus)
    (M := C.M) (N := C'.M) (x := U.y b) (y := U'.y b')
    j H.levi B'.j B'.hj B.j a n ha hy B.g B'.g (A.chart_adjoint j B B' hj hY)
    C.P.inclusion C'.P.inclusion A.torus A.inclusion B.c B'.c B.conj B'.conj hjP (fun _ => rfl)
    ν (C'.L.weight x)

include ha hy hj hY in
/-- The two ordinary charts assign identical dual lattice coordinates to each
cocharacter of the common finite model. -/
theorem TorusAlignment.chart_coordinates (hjP : ∀ z : P, j (algebraMap P Ω z) = algebraMap P L z)
    (ν : cocharacterLattice (baseChanged F P B.T)) :
    B.fieldCoordinates P ν = B'.fieldCoordinates P (cocharacterLattice.congr (factor a P) ν) := by
  change B.cocharacters.symm (cocharacterLattice.towerExtension F P Ω B.T ν) =
    B'.cocharacters.symm (cocharacterLattice.towerExtension E P L B'.T
      (cocharacterLattice.congr (factor a P) ν))
  apply D.datum.flip.toPerfPair.injective
  refine LinearMap.ext fun x => ?_
  change D.datum.toLinearMap x _ = D.datum.toLinearMap x _
  rw [← B.pairing, ← B'.pairing, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact A.chart_pairing j B B' a n ha hy hj hY hjP ν x

end Langlands.Endoscopy.Weighted
