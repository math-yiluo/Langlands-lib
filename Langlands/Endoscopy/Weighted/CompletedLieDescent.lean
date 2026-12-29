import Langlands.Endoscopy.Weighted.ScalarGalois
import Langlands.GroupScheme.Lie.GaloisFixedDescent
import Langlands.GroupScheme.Rational.FixedTopology
import Langlands.Ngo.Counting.CompletedPointsProof

/-! # Frobenius descent of group and Lie points over the unramified completion -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.GaloisPointComparison Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open scoped ValuativeRel CategoryTheory.MonObj RationalLie
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 150000

namespace RationalLie
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
local notation "GK" => baseChanged F K G
private local instance : IsAffineHom (baseChanged F K G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F K))
  infer_instance

variable (K) in
theorem extend_smul (g : rationalPoints G) (x : Space G) :
    extend K (g • x) = rationalExtend F K G g • extend K x := by
  have h : Lie.affineBaseChangeEquiv F K G K
      (AffineWeil.sectionsCoeffEquiv K GK (rationalExtend F K G g)) =
      Lie.affineMap G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F G g) := by
    have he (q : Lie.AffinePoints GK K) : Lie.affineBaseChangeEquiv F K G K q =
        (affinePointsBaseChangeMulEquiv F K K G).symm q := by
      apply Over.OverMorphism.ext
      rw [Lie.affineBaseChangeEquiv_left, affinePointsBaseChangeMulEquiv_symm_left]
    rw [rationalExtend_eq_baseChangeSectionHom, AffineWeil.sectionsCoeffEquiv_baseChangeSectionHom,
      he, MulEquiv.symm_apply_apply]
    rfl
  let b := Lie.kernelBaseChangeLinearEquiv F K G K
  change b.symm (lieKernelMapLinear G (Algebra.ofId F K)
      (adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) x)) =
    adjoint GK K (AffineWeil.sectionsCoeffEquiv K GK (rationalExtend F K G g))
      (b.symm (lieKernelMapLinear G (Algebra.ofId F K) x))
  apply b.injective
  dsimp only [b]
  rw [LinearEquiv.apply_symm_apply, Lie.kernelBaseChangeLinearEquiv_adjoint,
    LinearEquiv.apply_symm_apply, adjoint_naturality, h]

variable [LocallyOfFiniteType G.X.hom]

variable (K G) in
theorem extend_injective : Function.Injective (extend K (G := G)) := by
  intro x y h
  apply Lie.lieKernelMapLinear_base_injective F K G
  exact (Lie.kernelBaseChangeLinearEquiv F K G K).symm.injective h

/-- Descent needs only the fixed field of the given automorphism. -/
theorem extend_range (σ : K ≃ₐ[F] K) (hs : ∀ z, σ z = z → z ∈ Set.range (algebraMap F K))
    (x : Space GK) : Lie.baseChangeGaloisEquiv F K G σ x = x ↔ x ∈ Set.range (extend K (G := G)) := by
  constructor
  · intro hx
    let b := Lie.kernelBaseChangeLinearEquiv F K G K
    have hf : lieKernelMapLinear G σ.toAlgHom (b x) = b x := by
      rw [Lie.baseChangeGaloisEquiv_apply] at hx
      exact b.symm_apply_eq.mp hx
    let c := Lie.finiteCoordinates G
    have hc (i) : c.equiv (CommAlgCat.of F K) (b x) i ∈ Set.range (algebraMap F K) := by
      apply hs
      have h : c.equiv (CommAlgCat.of F K) (lieKernelMapLinear G σ.toAlgHom (b x)) =
          fun j => σ (c.equiv (CommAlgCat.of F K) (b x) j) :=
        c.naturality (CommAlgCat.ofHom σ.toAlgHom) (b x)
      rw [hf] at h
      exact congrFun h.symm i
    choose f h using hc
    let y := (c.equiv (CommAlgCat.of F F)).symm f
    refine ⟨y, ?_⟩
    change b.symm (lieKernelMapLinear G (Algebra.ofId F K) y) = x
    apply b.symm_apply_eq.mpr
    apply (c.equiv (CommAlgCat.of F K)).injective
    have hn : c.equiv (CommAlgCat.of F K) (lieKernelMapLinear G (Algebra.ofId F K) y) =
        fun j => algebraMap F K (c.equiv (CommAlgCat.of F F) y j) :=
      c.naturality (CommAlgCat.ofHom (Algebra.ofId F K)) y
    rw [hn, show c.equiv (CommAlgCat.of F F) y = f from LinearEquiv.apply_symm_apply _ _]
    exact funext h
  · rintro ⟨y, rfl⟩
    exact conjugate_extend σ y

/-- Semilinear conjugation viewed as a map of points. -/
def onSpace (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (σ : K ≃ₐ[F] K) (x : Space (baseChanged F K G)) : Space (baseChanged F K G) :=
  Lie.baseChangeGaloisEquiv F K G σ x

end RationalLie

namespace CompletedLie
open Ngo.Counting
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (Fr : Gal(SeparableClosure F/F))
  (hFr : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
    Galois.FiniteField.geometricFrobenius 𝓀[F])
  (G : GroupScheme (Spec (CommRingCat.of F))) [LocallyOfFiniteType G.X.hom]
local notation "L" => CompletedField F
local notation "τ" => completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))

section Lie
variable [IsAffineHom G.X.hom]
private local instance : IsAffineHom (baseChanged F (CompletedField F) G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F (CompletedField F)))
  infer_instance

include hFr in
theorem fixed_iff (x : RationalLie.Space (baseChanged F L G)) :
    RationalLie.onSpace G τ x = x ↔ x ∈ Set.range (RationalLie.extend L (G := G)) := by
  have hlift := ((completedPoints F).2 Fr hFr).1
  obtain ⟨_, ⟨_, hj⟩, _⟩ := completedFixed F
  exact RationalLie.extend_range τ (fun z => ((hj Fr hlift).2 z).mp) x

/-- Rational Lie points as the fixed vectors of completed Frobenius. -/
def equiv : RationalLie.Space G ≃
    {x : RationalLie.Space (baseChanged F L G) // RationalLie.onSpace G τ x = x} :=
  Equiv.ofBijective (fun y => ⟨RationalLie.extend L y, RationalLie.conjugate_extend τ y⟩) (by
    constructor
    · exact fun _ _ h => RationalLie.extend_injective L G (congrArg Subtype.val h)
    · intro x
      obtain ⟨y, hy⟩ := (fixed_iff Fr hFr G x.val).mp x.property
      exact ⟨y, Subtype.ext hy⟩)
end Lie

section Group
variable [IsAffine G.X.left]

include hFr in
theorem group_fixed_iff (g : rationalPoints (baseChanged F L G)) :
    rationalConjugate F L G τ g = g ↔ g ∈ (rationalExtend F L G).range := by
  apply (baseChangeCoeffEquiv F L G).injective.eq_iff.symm.trans
  rw [baseChangeCoeffEquiv_rationalConjugate]
  constructor
  · intro hg
    obtain ⟨_, _, h⟩ := ((completedPoints F).2 Fr hFr).2
    obtain ⟨_, _, _, _, _, _, _, E, _, he⟩ := h G
    let y := E.symm ⟨baseChangeCoeffEquiv F L G g, hg⟩
    obtain ⟨a, ha⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F (SeparableClosure F) G
      y.val).mpr y.property
    refine ⟨(rationalCoeffEquiv F G).symm a, (baseChangeCoeffEquiv F L G).injective ?_⟩
    rw [baseChangeCoeffEquiv_rationalExtend, MulEquiv.apply_symm_apply, ← he a y ha.symm]
    exact congrArg Subtype.val (E.apply_symm_apply _)
  · rintro ⟨a, rfl⟩
    rw [baseChangeCoeffEquiv_rationalExtend, GaloisPoint.conjugate_extend]
end Group
end CompletedLie
end Langlands.Endoscopy.Weighted
