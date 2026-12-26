import Langlands.Endoscopy.Weighted.UnitToralTransport
import Langlands.Endoscopy.Weighted.ToralLeviModel
import Langlands.Endoscopy.Weighted.ScalarGalois
import Langlands.Endoscopy.Weighted.ToralDeterminant
import Langlands.GroupScheme.IntegralModel.BaseChangeCoefficientHom
import Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawaProof
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.GenericTorusCocharacter
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Reductive.GaloisPinningMaximalSplit

/-! # Integral transport over a splitting field of the Levi torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard RationalLie
open GroupScheme.GaloisPointComparison
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

namespace RationalLie
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (j : T.toGrp ⟶ G)

/-- A Lie vector whose full centralizer is a given split maximal torus. -/
structure SplitToralTarget (z : Space G) : Prop where
  split : IsSplitTorus T.toGrp
  maximal : IsMaximalTorus j
  centralizer : (Lie.elementCentralizer G z.toMul).IsRepresentedBy j

variable {j}

theorem SplitToralTarget.direction {z : Space G} (h : SplitToralTarget j z)
    {M : IntegralModel ↥𝒪[F] F G} (hm : IsReductive M.group)
    {N : IntegralModel ↥𝒪[F] F T.toGrp} (hn : RelativeTorus.IsTorus N.group)
    (φ : N.Hom M j) (hu : lieDiscriminantFactor F z = 1) :
    ∃ χ, UnitToralDirection M χ z := by
  have hG := M.isConnectedReductive_generic_of_isReductive hm
  obtain ⟨ν, hν⟩ := h.split.exists_cocharacter_centralizer j
  obtain ⟨τ, hτ⟩ := IntegralModel.torusModelCocharacter F _ N hn (CommGroupScheme.groupHom ν)
  refine ⟨τ ≫ φ.hom, hG, M.isConnectedReductive_special_of_isReductive hm,
    ⟨T, j, h.maximal, h.centralizer⟩, ?_, hu⟩
  rw [IntegralModel.genericCocharacter, Dynamic.baseChangeCocharacter_comp, Category.assoc,
    φ.generic_comm, ← Category.assoc, hτ, hν, maximalTorusCentralizer F G hG T j h.maximal,
    h.centralizer.2]

end RationalLie

variable {E : Type u} [Field E] [Algebra F E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [ValuativeExtension F E]

theorem ord_zero_extend {a : F} (ha : FML.ord F a = 0) : FML.ord E (algebraMap F E a) = 0 := by
  rw [← FML.ord_one E, ← map_one (algebraMap F E)]
  apply le_antisymm
  · rw [FML.ord_le_ord_iff, ValuativeExtension.vle_iff_vle, ← FML.ord_le_ord_iff, ha, FML.ord_one]
  · rw [FML.ord_le_ord_iff, ValuativeExtension.vle_iff_vle, ← FML.ord_le_ord_iff, ha, FML.ord_one]

namespace LocalLevi.ToralModel
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} (A : C.ToralModel)
    [Algebra ↥𝒪[F] ↥𝒪[E]] [Algebra ↥𝒪[F] E]
    [IsScalarTower ↥𝒪[F] ↥𝒪[E] E] [IsScalarTower ↥𝒪[F] F E]
local notation "B" => GroupScheme.baseChange (algebraBaseMap F E)
local notation "ME" => baseChanged F E C.M

private local instance affine {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F E G).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F E)))
private local instance affineSource {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffine (baseChanged F E G).X.left := isAffine_of_isAffineHom (baseChanged F E G).X.hom
private local instance finiteType {G : GroupScheme (Spec (CommRingCat.of F))} [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType (baseChanged F E G).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom (baseMap F E)))

include A in
/-- Over a local splitting field, replace a diagonalizer by one whose
ambient image is integral. The field extension may be ramified. -/
theorem improve {x : Space C.M} (hx : Lie.targetMapLinear C.i F x ∈ RationalLie.lattice C.B)
    (hu : FML.ord F (lieDiscriminant F x) = 0)
    (g : rationalPoints ME)
    (hs : IsSplitTorus ((B).obj C.P.torus.toGrp))
    (hz : (Lie.elementCentralizer ME (g • RationalLie.extend E x).toMul).IsRepresentedBy
      ((B).map C.P.inclusion)) :
    ∃ k : rationalPoints ME, rationalPoints.map ((B).map C.i) k ∈
        (C.B.baseChange ↥𝒪[E] E).integralPoints ∧
      k • RationalLie.extend E x = g • RationalLie.extend E x := by
  let : Smooth C.M.X.hom := C.redM.smooth
  have h₀ := (maximalTorusBaseChange F (SeparableClosure F) C.M _ C.P.inclusion
    C.P.isTorus_torus C.P.isClosedSubgroup_inclusion).mpr C.P.isMaximalTorus
  have hmax := (maximalTorusBaseChange F E C.M _ C.P.inclusion h₀.1 h₀.2.1).mp h₀
  have ht : SplitToralTarget (T := (CommGroupScheme.baseChange (algebraBaseMap F E)).obj C.P.torus)
      ((B).map C.P.inclusion) (g • RationalLie.extend E x) := ⟨hs, hmax, hz⟩
  have hd : lieDiscriminant E (RationalLie.extend E x) = algebraMap F E (lieDiscriminant F x) := by
    rw [← LeviDiscriminant.lieDiscriminant_lieEquiv (Lie.kernelBaseChangeLieEquiv F E C.M)]
    have he : Lie.kernelBaseChangeLieEquiv F E C.M (RationalLie.extend E x) =
        lieKernelMapLinear C.M (Algebra.ofId F E) x := by
      apply Additive.toMul.injective
      exact (Lie.kernelBaseChangeEquiv F E C.M E).apply_symm_apply _
    rw [he, GeometricLie.discriminant_extend]
  have hunit : lieDiscriminantFactor E (g • RationalLie.extend E x) = 1 := by
    rw [lieDiscriminantFactor, LeviDescentActual.lieDiscriminant_smul_rational, hd,
      LocalField.residueNormalizedAbsoluteValue_of_ord_eq E (n := 0) (ord_zero_extend (E := E) hu)]
    simp
  obtain ⟨χ, hχ⟩ := ht.direction (A.reductive.baseChange (Spec.algebraMap ↥𝒪[F] ↥𝒪[E]))
    (A.relative.baseChange (Spec.algebraMap ↥𝒪[F] ↥𝒪[E])) (A.map.baseChangeCoefficients ↥𝒪[E] E) hunit
  have hy : RationalLie.extend E x ∈ RationalLie.lattice (A.levi.baseChange ↥𝒪[E] E) :=
    A.levi.baseChangeMap_mem_lieLattice ↥𝒪[E] E (Y := (GenericLie.equiv ↥𝒪[F] C.M).symm x)
      ((A.mem_lattice_iff x).mpr hx)
  obtain ⟨k, hk, he⟩ := hχ.exists_integral_diagonalizer hy g rfl
  exact ⟨k, (A.inclusion.baseChangeCoefficients ↥𝒪[E] E).map_mem_integralPoints hk, he⟩

end LocalLevi.ToralModel
end Langlands.Endoscopy.Weighted
