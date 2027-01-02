import Langlands.Endoscopy.Weighted.FacetCoverLineTransport
import Langlands.Endoscopy.Weighted.DiagramExistenceTorus
import Langlands.GroupScheme.SL2CentralExtension.Uniqueness
import Langlands.GroupScheme.SpecialLinearTernaryLift

/-! # Geometric generators on a simply connected derived cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open GroupScheme.SpecialLinear.BinaryPresentation GroupScheme.SpecialLinear.TernaryPresentation
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 14000

namespace CoverConstruction

attribute [local instance] Facet.affineBaseChange RationalPinned.gaAffine

local notation "SL" E => Matrix.SpecialLinearGroup (Fin 2) E

section Perfect
variable {E : Type u} [Field E]

private theorem twist_rotation (c : Eˣ) : conjDiag c (rotation E) = diag c * rotation E := by
  apply Subtype.ext
  simp only [rotation, map_mul, conjDiag_lower, conjDiag_upper, Matrix.SpecialLinearGroup.coe_mul,
    coe_diag, coe_lower, coe_upper]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, c.ne_zero]

private theorem twist_diag (c v : Eˣ) : conjDiag c (diag v) = diag v := by
  apply Subtype.ext
  rw [coe_conjDiag, coe_diag]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem map_rotation (σ : E →+* E) :
    Matrix.SpecialLinearGroup.map σ (rotation E) = rotation E := by
  simp only [rotation, map_mul, map_upper, map_lower, map_neg, map_one]

private theorem sl_perfect [Infinite E] : _root_.commutator (SL E) = ⊤ := by
  classical
  obtain ⟨a, ha⟩ := ({0, 1, -1} : Finset E).exists_notMem
  have ha' : a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 := by simpa using ha
  exact Matrix.SL2.commutator_eq_top ha'.1 (sq_ne_one_iff.mpr ha'.2)

private theorem lift_unique [Infinite E] {U V : Type*} [Group U] [Group V]
    (f : U →* V) (hf : ∀ x, f x = 1 → x ∈ Subgroup.center U)
    (φ ψ : (SL E) →* U) (hpos : ∀ t, f (φ (upper t)) = f (ψ (upper t)))
    (hneg : ∀ t, f (φ (lower t)) = f (ψ (lower t))) : φ = ψ := by
  have h : f.comp φ = f.comp ψ := hom_ext hpos hneg
  have hc (g : SL E) : φ g * (ψ g)⁻¹ ∈ Subgroup.center U := by
    apply hf
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact DFunLike.congr_fun h g
  exact MonoidHom.ext fun g => SL2CentralExtension.eq_on_commutator_of_centralDifference φ ψ hc g
    (by rw [sl_perfect]; exact Subgroup.mem_top _)

end Perfect

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P}
  {H J : GroupScheme (Spec (CommRingCat.of F))} {d : H ⟶ C.G} {π : J ⟶ H}
  {I₀ : Type i} {β : Module.Basis I₀ ℤ (Chart.corootModule R)}

local notation "K" => SeparableClosure F

private theorem central (h : IsSimplyConnectedDerivedCover d π)
    (x : GeometricLie.Points K J) (hx : onPoints (π ≫ d) x = 1) :
    x ∈ Subgroup.center (GeometricLie.Points K J) := by
  have hc := (isCentral_kernelι_iff _).mp h.isCentral_kernel_comp _ x hx
  exact Subgroup.mem_center_iff.mpr (fun y => (commute_of_mem_center hc y).eq.symm)

private theorem conjugate (h : IsSimplyConnectedDerivedCover d π) (S : System C (π ≫ d) β)
    (σ : Gal(K/F)) (z : GeometricLie.Points K J) (a b : R) (c : Kˣ)
    (hz : ∀ t, ∃ t', onPoints (π ≫ d) z * (σ • C.point t) * (onPoints (π ≫ d) z)⁻¹ = C.point t')
    (hd : adjoint C.G K (onPoints (π ≫ d) z) (σ • C.root a) = c.val • C.root b) :
    ∀ g : SL K, z * (σ • S.rep a g) * z⁻¹ =
      S.rep b (conjDiag c (Matrix.SpecialLinearGroup.map σ.toRingHom g)) := by
  obtain ⟨hp, hm⟩ := transport C σ (onPoints (π ≫ d) z) hz (S.line a) (S.line b) c
    (S.tangent a) (S.tangent b) hd
  let φ := (MulAut.conj z).toMonoidHom.comp ((GaloisPoint.conjugate F K J σ).comp (S.rep a))
  let ψ := (S.rep b).comp ((conjDiag c).comp (Matrix.SpecialLinearGroup.map σ.toRingHom))
  have hφ (g : SL K) : onPoints (π ≫ d) (φ g) =
      onPoints (π ≫ d) z * (σ • onPoints (π ≫ d) (S.rep a g)) * (onPoints (π ≫ d) z)⁻¹ := by
    change onPoints (π ≫ d) (z * (σ • S.rep a g) * z⁻¹) = _
    rw [map_mul, map_mul, map_inv, onPoints, DiagramExistence.affinePointsTarget_galois]
  have hψ (g : SL K) : ψ g = S.rep b (conjDiag c (Matrix.SpecialLinearGroup.map σ.toRingHom g)) := rfl
  have he : φ = ψ := by
    apply lift_unique (onPoints (π ≫ d)) (central h)
    · intro t
      rw [hφ, S.pos, hψ, map_upper, conjDiag_upper, S.pos]
      exact hp t
    · intro t
      rw [hφ, S.neg, hψ, map_lower, conjDiag_lower, S.neg]
      exact hm t
  exact DFunLike.congr_fun he

end CoverConstruction

open CoverConstruction

/-- The root vectors of a chart give normalized geometric generators on any supplied
simply connected derived cover, in any integral basis of the coroot span. -/
theorem facetCoverGenerators : FacetCoverGeneratorsStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C H J _ d π h I₀ _ β
  let K := SeparableClosure F
  obtain ⟨S⟩ := system C d π h β
  refine ⟨{ tor := S.tor
            inj := S.inj
            cor := fun a => (S.rep a).comp (matrixRelations K).h
            coord := S.coord
            projects := ?_
            lift := fun a => S.rep a (rotation K)
            root := ?_
            square := S.square
            generate := S.generate
            conjugate := ?_ }⟩
  · intro a v
    obtain ⟨t, ht, hv⟩ := chartEquiv_coroot C a v
    exact ⟨t, (S.cor a v).trans ht, hv⟩
  · intro a
    exact (congrArg (C.IsRootLift a 1) (S.rotation_image a)).mpr
      (isLift C (S.line a) (S.tangent a))
  · intro σ z w a b c hz _ _ hd
    have hσ := CoverConstruction.conjugate h S σ z a b c (fun t => by
      obtain ⟨t', he, _⟩ := hz t
      exact ⟨t', he⟩) hd
    constructor
    · have he := hσ (rotation K)
      rw [map_rotation, twist_rotation, map_mul] at he
      exact he
    · intro v
      have he := hσ (diag v)
      rw [map_diag, twist_diag] at he
      exact he

end Langlands.Endoscopy.Weighted.Facet
