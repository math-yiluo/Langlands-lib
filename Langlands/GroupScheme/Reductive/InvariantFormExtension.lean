import Langlands.GroupScheme.Lie.InvariantSecondForm
import Langlands.GroupScheme.Reductive.InvariantFormRoots
import Langlands.Ngo.ToralQuadraticForm
import Langlands.Ngo.ChevalleyRestrictionProof
import Langlands.Ngo.ToralTangentProof
import Langlands.Ngo.ToralCentralizer
import Langlands.GroupScheme.Absolute.RegularCocharacterMaximal
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof

/-! # Invariant forms on a split reductive Lie algebra with prescribed toral values

Let `G` be a connected reductive group over a field `k` of characteristic zero with a split
pinning `p`, maximal torus `T` and character lattice `X`. Every symmetric nondegenerate bilinear
form `q` on the toral points `X →+ k` that is invariant under the Weyl group is the restriction
of a symmetric nondegenerate bilinear form `B` on `𝔤 = Lie(G)(k)` that is invariant under the
adjoint action of `G(k)` and under the bracket (`exists_invariantForm`).

The quadratic polynomial of `q` is a Weyl-invariant polynomial on the toral Lie algebra
(`Ngo.ToralQuadraticForm.quadratic_mem_toralInvariants`); by the Chevalley restriction theorem
(`Ngo.chevalleyRestriction`) it is the restriction of an adjoint-invariant function `Φ` on `𝔤`,
and `B` is the second-order form of `Φ` (`InvariantSecondForm.form`). Its toral values are read
off at the jet `ε₁ ξ + ε₂ ζ` (`form_toralVector`), and nondegeneracy comes from the root-space
decomposition (`InvariantFormRoots.nondegenerate_of_toral`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme.InvariantFormExtension

open Langlands.GroupScheme.Lie Langlands.Algebra.SymmetricAlgebraJet
  Langlands.GroupScheme.Lie.InvariantSecondForm

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

section Coord

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {A : Type u} [CommRing A] [Algebra k A]

theorem characterValue_fst (ξ : lieKernel T.toGrp A) (χ : characterLattice T) :
    (characterValue χ ξ.val : DualNumber A).fst = 1 := by
  have h := CocharacterDatum.characterValue_affineMap χ (TrivSqZeroExt.fstHom k A A) ξ.val
  have h1 : affineMap T.toGrp (TrivSqZeroExt.fstHom k A A) ξ.val = 1 := ξ.property
  rw [h1, CocharacterDatum.characterValue_one] at h
  exact (congrArg Units.val h).symm

theorem characterValue_snd_mul (ξ ζ : lieKernel T.toGrp A) (χ : characterLattice T) :
    (characterValue χ (ξ * ζ).val : DualNumber A).snd =
      (characterValue χ ξ.val : DualNumber A).snd + (characterValue χ ζ.val : DualNumber A).snd := by
  change (characterValue χ (ξ.val * ζ.val) : DualNumber A).snd = _
  rw [CocharacterDatum.characterValue_mul, Units.val_mul, TrivSqZeroExt.snd_mul,
    characterValue_fst ξ, characterValue_fst ζ]
  simp [add_comm]

theorem characterValue_snd_scale (c : A) (ξ : lieKernel T.toGrp A) (χ : characterLattice T) :
    (characterValue χ (lieKernelScale T.toGrp c ξ).val : DualNumber A).snd =
      c * (characterValue χ ξ.val : DualNumber A).snd := by
  rw [lieKernelScale_val, CocharacterDatum.characterValue_affineMap]
  exact GeneralLinear.DualNumber.epsilonScale_snd c _

theorem characterValue_snd_map {B : Type u} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (ξ : lieKernel T.toGrp A) (χ : characterLattice T) :
    (characterValue χ (lieKernelMap T.toGrp f ξ).val : DualNumber B).snd =
      f (characterValue χ ξ.val : DualNumber A).snd := by
  rw [lieKernelMap_val, CocharacterDatum.characterValue_affineMap]
  rfl

variable [IsAffineHom T.toGrp.X.hom]

/-- The jet `ε₁ ξ + ε₂ ζ` of torus tangent vectors corresponds to the point
`ε₁ a + ε₂ c` of the toral Lie algebra. -/
theorem isToralTangent_jet (ξ ζ : lieKernel T.toGrp k) (a c : k ⊗[ℤ] characterLattice T →ₗ[k] k)
    (ha : ∀ χ, a (1 ⊗ₜ χ) = (characterValue χ ξ.val : DualNumber k).snd)
    (hc : ∀ χ, c (1 ⊗ₜ χ) = (characterValue χ ζ.val : DualNumber k).snd) :
    Ngo.IsToralTangent (jet T.toGrp (Additive.ofMul ξ) (Additive.ofMul ζ)).toMul (taylor a c) := by
  intro χ
  have hζ : (jet T.toGrp (Additive.ofMul ξ) (Additive.ofMul ζ)).toMul =
      lieKernelScale T.toGrp (firstUnit k) (lieKernelMap T.toGrp (inclusion k) ξ) *
        lieKernelScale T.toGrp (secondUnit k) (lieKernelMap T.toGrp (inclusion k) ζ) := rfl
  rw [hζ, characterValue_snd_mul, characterValue_snd_scale, characterValue_snd_scale,
    characterValue_snd_map, characterValue_snd_map]
  simp only [Ngo.toralLinear, taylor, SymmetricAlgebra.lift_ι_apply, firstSecond_apply, ha, hc]
  ext <;> simp [firstUnit, secondUnit, InvariantSecondForm.inclusion]

end Coord

section Jet

variable {R : CommRingCat.{u}} {H G : GroupScheme (Spec R)} [IsAffineHom H.X.hom]
  [IsAffineHom G.X.hom] {A : Type u} [CommRing A] [Algebra R A]

/-- Jets commute with the differential of a homomorphism. -/
theorem jet_targetMapLinear (f : H ⟶ G) (u v : Additive (lieKernel H A)) :
    jet G (targetMapLinear f A u) (targetMapLinear f A v) =
      targetMapLinear f (Test A) (jet H u v) := by
  rw [jet, jet, map_add, map_smul, map_smul, lieKernelMapLinear_targetMapLinear,
    lieKernelMapLinear_targetMapLinear]

end Jet

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

/-- **Toral values of the second-order form.** If `r` restricts functions on `𝔤` to the toral
Lie algebra, the form of `Φ` on toral vectors is the second-order coefficient of `r Φ`. -/
theorem form_toralVector (p : SplitPinning G) (Φ : functionAlgebra G)
    {r : functionAlgebra G →ₐ[k] Ngo.toralAlgebra k (characterLattice p.torus)}
    (hr : Ngo.IsToralRestriction p r) (ξ ζ : lieKernel p.torus.toGrp k)
    (a c : k ⊗[ℤ] characterLattice p.torus →ₗ[k] k)
    (ha : ∀ χ, a (1 ⊗ₜ χ) = (characterValue χ ξ.val : DualNumber k).snd)
    (hc : ∀ χ, c (1 ⊗ₜ χ) = (characterValue χ ζ.val : DualNumber k).snd) :
    form G Φ k (Ngo.toralVector p ξ) (Ngo.toralVector p ζ) = secondCoeff (r Φ) a c := by
  have : IsAffineHom p.torus.toGrp.X.hom := p.isSplitTorus.isAffineHom
  rw [form_apply, secondCoeff, ← evaluation_jet]
  have hj := jet_targetMapLinear (A := k) p.inclusion (Additive.ofMul ξ) (Additive.ofMul ζ)
  have h := congrArg (fun F : functionAlgebra G →ₐ[k] Test k => (F Φ).snd.snd)
    (hr (Test k) _ (taylor a c) (isToralTangent_jet ξ ζ a c ha hc))
  change (evaluation G (Test k) (jet G (targetMapLinear p.inclusion k (Additive.ofMul ξ))
    (targetMapLinear p.inclusion k (Additive.ofMul ζ))) Φ).snd.snd = _
  rw [hj]
  exact h.symm

/-- **Invariant forms with prescribed toral values.** Every symmetric nondegenerate Weyl-invariant
form `q` on the toral points of a split pinning is the restriction of a symmetric nondegenerate
form on `Lie(G)(k)` invariant under `Ad(G(k))` and under the bracket. -/
theorem exists_invariantForm [CharZero k] [LocallyOfFiniteType G.X.hom] (p : SplitPinning G)
    (q : LinearMap.BilinForm k (characterLattice p.torus →+ k)) (hq : q.IsSymm)
    (hnd : q.Nondegenerate)
    (hW : ∀ w : p.rootDatum.weylGroup, ∀ U V : characterLattice p.torus →+ k,
      q (U.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom)
        (V.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom) = q U V) :
    ∃ B : LinearMap.BilinForm k (Additive (lieKernel G k)), B.IsSymm ∧ B.Nondegenerate ∧
      (∀ (g : AffinePoints G k) (x y : Additive (lieKernel G k)),
        B (adjoint G k g x) (adjoint G k g y) = B x y) ∧
      (∀ z x y : Additive (lieKernel G k), B ⁅z, x⁆ y + B x ⁅z, y⁆ = 0) ∧
      ∀ (ξ ζ : lieKernel p.torus.toGrp k) (U V : characterLattice p.torus →+ k),
        (∀ χ, (characterValue χ ξ.val : DualNumber k).snd = U χ) →
        (∀ χ, (characterValue χ ζ.val : DualNumber k).snd = V χ) →
        B (Ngo.toralVector p ξ) (Ngo.toralVector p ζ) = q U V := by
  classical
  have : IsAffineHom p.torus.toGrp.X.hom := p.isSplitTorus.isAffineHom
  obtain ⟨hfree, hfin⟩ :=
    TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus
  let b := Module.Free.chooseBasis ℤ (characterLattice p.torus)
  have hf := Ngo.ToralQuadraticForm.quadratic_mem_toralInvariants b q p.rootDatum hW
  obtain ⟨e, ⟨r, hr, her⟩, -⟩ := Ngo.chevalleyRestriction k G p (Or.inl ringChar.eq_zero)
  obtain ⟨Φ, hΦ, hrΦ⟩ : ∃ Φ ∈ Ngo.adjointInvariants G,
      r Φ = Ngo.ToralQuadraticForm.quadratic b q :=
    ⟨_, (e.symm ⟨_, hf⟩).property, by rw [← her, AlgEquiv.apply_symm_apply]⟩
  have htor : ∀ (ξ ζ : lieKernel p.torus.toGrp k) (U V : characterLattice p.torus →+ k),
      (∀ χ, (characterValue χ ξ.val : DualNumber k).snd = U χ) →
      (∀ χ, (characterValue χ ζ.val : DualNumber k).snd = V χ) →
      form G Φ k (Ngo.toralVector p ξ) (Ngo.toralVector p ζ) = q U V := by
    intro ξ ζ U V hU hV
    let a := LinearMap.liftBaseChange k U.toIntLinearMap
    let c := LinearMap.liftBaseChange k V.toIntLinearMap
    have ha : ∀ χ, a (1 ⊗ₜ χ) = U χ := fun χ => by simp [a]
    have hc : ∀ χ, c (1 ⊗ₜ χ) = V χ := fun χ => by simp [c]
    rw [form_toralVector p Φ hr ξ ζ a c (fun χ => (ha χ).trans (hU χ).symm)
      (fun χ => (hc χ).trans (hV χ).symm), hrΦ]
    exact Ngo.ToralQuadraticForm.secondCoeff_quadratic b q hq a c ha hc
  refine ⟨form G Φ k, form_isSymm G Φ k, ?_, fun g x y => form_adjoint G Φ hΦ g x y,
    form_lie G Φ hΦ, htor⟩
  refine InvariantFormRoots.nondegenerate_of_toral p.isConnectedReductive p.isSplitTorus
    p.inclusion p.isMaximalTorus p.rootDatum p.isRootDatum _ (form_isSymm G Φ k)
    (form_lie G Φ hΦ) ?_
  intro x hx hxy
  have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
  have hx' := AbsoluteBorelOvergroup.weightSpace_zero_le_tangentSubmodule p.isConnectedReductive
    p.isSplitTorus p.inclusion p.isMaximalTorus le_rfl hx
  rw [RelativeRoot.tangentSubmodule_range] at hx'
  obtain ⟨ξ, rfl⟩ := hx'
  obtain ⟨eT, heT, -⟩ := Ngo.toralTangent k p.torus p.isSplitTorus
  have hU : ∀ χ, (characterValue χ ξ.toMul.val : DualNumber k).snd =
      Ngo.ToralQuadraticForm.toralPoint (eT k ξ.toMul) χ := fun χ => (heT k ξ.toMul χ).symm
  have hU0 : Ngo.ToralQuadraticForm.toralPoint (eT k ξ.toMul) = 0 := by
    apply hnd.1
    intro V
    let φ : Ngo.toralAlgebra k (characterLattice p.torus) →ₐ[k] k :=
      SymmetricAlgebra.lift (LinearMap.liftBaseChange k V.toIntLinearMap)
    have hζ := heT k ((eT k).symm φ)
    rw [Equiv.apply_symm_apply] at hζ
    have hV : ∀ χ, (characterValue χ ((eT k).symm φ).val : DualNumber k).snd = V χ := by
      intro χ
      rw [← hζ χ]
      simp [φ, Ngo.toralLinear]
    rw [← htor ξ.toMul _ _ V hU hV]
    exact hxy _ (targetMap_mem_weightSpace_zero p.inclusion _)
  have hξ : ξ.toMul = 1 := by
    apply (eT k).injective
    apply Ngo.toralAlgHom_ext k
    intro χ
    rw [heT k ξ.toMul χ, heT k 1 χ, hU χ, hU0]
    simp [CocharacterDatum.characterValue_one]
  have h0 : ξ = 0 := by
    rw [← ofMul_toMul ξ, hξ, ofMul_one]
  rw [h0, map_zero]

end Langlands.GroupScheme.InvariantFormExtension
