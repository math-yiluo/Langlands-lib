import Langlands.Endoscopy.Data.SL2RootValue
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.IntegralModel.TorusModelPowerIntegrality
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.SimplyConnected.SplitNecessityIndependentProof
import Langlands.GroupScheme.SpecialLinearSimplyConnected

/-! # The ordinary dual root test for the elliptic torus of SL₂ -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Data.SL2EllipticTorus

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u v

variable (F E K : Type u) [Field F] [CharZero F] [Field E] [Field K] [Algebra F E]
  [Algebra F K] [FiniteDimensional F E] [IsSepClosure F K]
  (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)
  {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  (q : W →ₜ* (K ≃ₐ[F] K)) (hq : DenseRange q)
  (a : AlgebraicFundamentalGroup.Choice F (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)))
  (i : a.torus ≅ WeilGm.normOneCommGroupScheme (CommRingCat.of F) E)

local notation "H" => WeilGm.normOneCommGroupScheme (CommRingCat.of F) E
local notation "S" => SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "TK" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F K)) a.torus
local notation "SK" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) (S)
local notation "ιK" => _root_.CategoryTheory.Functor.map
  (GroupScheme.baseChange (algebraBaseMap F K)) a.inclusion
local notation "X" => splitCharacters F K a.torus
local notation "eT" => quadraticMatchedTorus F E K h₂ τ q hq a i

local instance normOneAffine : IsAffineHom (H).toGrp.X.hom :=
  (WeilGm.normOne_isTorus_of_finite_separable F E).isConnectedReductive_of_fieldSplitting.isAffineHom

local instance slBaseAffine : IsAffineHom (SK).X.hom := by
  have hs := isSimplyConnectedFieldExtension F K _ (SpecialLinear.isSimplyConnected (Fin 2) F)
  exact hs.isSemisimple.isConnectedReductive.isAffineHom

/-- The endoscopic torus contributes no roots to the ordinary root product. -/
theorem quadratic_rootFinsetFrom :
    rootFinsetFrom K a.inclusion (𝟙 (H).toGrp) i.inv = ∅ := by
  have hs := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K)
    (H) (WeilGm.normOne_isTorus_of_finite_separable F E)
  have hzero : rootSet (T := H) K (𝟙 (H).toGrp) = ∅ := by
    let : Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj (H).toGrp).X.hom :=
      hs.smooth
    let : IsCommMonObj ((GroupScheme.baseChange (algebraBaseMap F K)).obj (H).toGrp).X :=
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj (H)).comm
    exact roots_eq_empty_of_isCommMonObj hs _
  simp [rootFinsetFrom, hzero]

/-- The dual norm for a choice of root datum on the geometric maximal torus. -/
def quadraticRootNorm {J : Type u} (P : RootDatum J X (a.lattice K)) : X → ℂˣ :=
  dualRootValue P (eT).sT

theorem quadraticRootNorm_eq_neg_one {J : Type u} [Finite J]
    (P : RootDatum J X (a.lattice K)) (hP : IsRootDatumOf (T := TK) ιK P)
    (hred : P.IsReduced) {α : X} (hα : α ∈ rootFinset K a.inclusion) :
    quadraticRootNorm F E K h₂ τ q hq a i P α = -1 := by
  have hsc := SpecialLinear.isSimplyConnected (Fin 2) F
  have hG := hsc.isSemisimple.isConnectedReductive
  have : Smooth (S).X.hom := hG.smooth
  have hi := (maximalTorusBaseChange F K (S) a.torus a.inclusion
    a.isMaximal.1 a.isMaximal.2.1).1 a.isMaximal
  have ht := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K)
    a.torus a.isMaximal.1
  have hspan := splitSimplyConnectedCorootSpanIndependent K (SK)
    (isSimplyConnectedFieldExtension F K _ hsc) (TK) ht ιK hi J P hP hred
  apply quadratic_dualRootValue F E K h₂ τ q hq a i P hspan
  rw [hP.2.1]
  exact (mem_rootFinset (roots_baseChange_finite hG a.inclusion ht)).mp hα

/-- The root hypothesis in the ordinary comparison of the MW and LS products. -/
theorem quadratic_rootCriterion {J : Type u} [Finite J]
    (P : RootDatum J X (a.lattice K)) (hP : IsRootDatumOf (T := TK) ιK P)
    (hred : P.IsReduced) :
    ∀ α ∈ rootFinset K a.inclusion, quadraticRootNorm F E K h₂ τ q hq a i P α = 1 ↔
      α ∈ rootFinsetFrom K a.inclusion (𝟙 (H).toGrp) i.inv := by
  intro α hα
  rw [quadraticRootNorm_eq_neg_one F E K h₂ τ q hq a i P hP hred hα,
    quadratic_rootFinsetFrom F E K a i]
  simp only [Finset.notMem_empty, iff_false]
  intro h
  have : (-1 : ℂ) = 1 := congrArg Units.val h
  norm_num at this

/-- A finite reduced datum furnishing the root test exists on the chosen torus. -/
theorem exists_quadratic_rootCriterion :
    ∃ (J : Type u) (_ : Finite J) (P : RootDatum J X (a.lattice K)),
      IsRootDatumOf (T := TK) ιK P ∧ P.IsReduced ∧
      ∀ α ∈ rootFinset K a.inclusion, quadraticRootNorm F E K h₂ τ q hq a i P α = 1 ↔
        α ∈ rootFinsetFrom K a.inclusion (𝟙 (H).toGrp) i.inv := by
  have hG := (SpecialLinear.isSimplyConnected (Fin 2) F).isSemisimple.isConnectedReductive
  have : Smooth (S).X.hom := hG.smooth
  have hi := (maximalTorusBaseChange F K (S) a.torus a.inclusion
    a.isMaximal.1 a.isMaximal.2.1).1 a.isMaximal
  have ht := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K)
    a.torus a.isMaximal.1
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence K (SK)
    (hG.baseChange_fieldPoint (algebraBaseMap F K)) (TK) ht ιK hi
  exact ⟨J, hJ, P, hP, hred, quadratic_rootCriterion F E K h₂ τ q hq a i P hP hred⟩

end Langlands.Endoscopy.Data.SL2EllipticTorus
