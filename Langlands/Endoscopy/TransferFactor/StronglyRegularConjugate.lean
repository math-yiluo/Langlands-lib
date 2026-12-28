import Langlands.Endoscopy.TransferFactor.RelativeStatements
import Langlands.Endoscopy.TransferFactor.TorusConjugationDescent
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Descent.ClosedSubgroups
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Torus.SplittingAssembly
import Langlands.GroupScheme.Torus.FrobeniusConjugate

/-! # Strong regularity is preserved by stable conjugacy -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open scoped _root_.CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- Let `i : T → G` be a maximal torus of a smooth affine group over `F`, `K` a separable closure
of `F` and `x ∈ G(K)` with `x⁻¹ σ(x) ∈ i(T(K))` for every `σ ∈ Aut(K/F)`. Then `Int(x) ∘ i_K`
descends to a maximal torus `j : T → G` over `F`, with `j(t) = x i(t) x⁻¹` for `t ∈ T(K)`. -/
theorem exists_isMaximalTorus_conj [IsSepClosure F K] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [Smooth G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (x : affinePoints G (CommAlgCat.of F K))
    (hgal : ∀ σ : K ≃ₐ[F] K, x⁻¹ * GaloisPoint.conjugate F K G σ x ∈
      (affinePointsTarget T.toGrp i (CommAlgCat.of F K)).range) :
    ∃ j : T.toGrp ⟶ G, IsMaximalTorus j ∧ ∀ t : affinePoints T.toGrp (CommAlgCat.of F K),
      affinePointsTarget T.toGrp j (CommAlgCat.of F K) t =
        x * affinePointsTarget T.toGrp i (CommAlgCat.of F K) t * x⁻¹ := by
  let b := algebraBaseMap F K
  let g := (basePoints F K G).symm x
  let f := (GroupScheme.baseChange b).map i ≫ (((GroupScheme.baseChange b).obj G).innerIso g).hom
  have hf : ∀ σ : K ≃ₐ[F] K,
      (GroupScheme.baseChange (galoisBaseMap F K σ)).map f ≫
          (descentBaseChangeIso b (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) G).hom =
        (descentBaseChangeIso b (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) T.toGrp).hom ≫
          f := by
    intro σ
    obtain ⟨τ₀, hτ₀⟩ := MonoidHom.mem_range.mp (hgal σ)
    have hτ : descentBasePoint b (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) G g =
        g * ((basePoints F K T.toGrp).symm τ₀ ≫ ((GroupScheme.baseChange b).map i).hom.hom) := by
      apply (basePoints F K G).injective
      rw [basePoints_descentBasePoint, map_mul, basePoints_comp_baseChange,
        MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hτ₀, mul_inv_cancel_left]
    simp only [f]
    rw [descent_conjugate_inclusion, descentBaseChangeIso_naturality, Category.assoc, hτ]
    congr 1
    exact inclusion_innerIso_mul (T := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i) g _
  have hT : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hi.1
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffineHom T.toGrp.X.hom := inferInstance
  let j := Descent.GaloisHom.hom f hf
  have hj : (GroupScheme.baseChange b).map j = f := Descent.GaloisHom.baseChange_hom f hf
  have hiK : IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i) :=
    (maximalTorusBaseChange F K G T i hi.1 hi.2.1).1 hi
  have hfK : IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj T) f := hiK.comp_iso _
  have : Flat b := (fieldExtension_fpqc F K).2.1
  have : Surjective b := (fieldExtension_fpqc F K).1
  have hjc : IsClosedSubgroup j :=
    IsClosedSubgroup.of_baseChange_of_isAffine b (by rw [hj]; exact hfK.2.1)
  refine ⟨j, IsMaximalTorus.of_baseChange (K := K) hjc (by rw [hj]; exact hfK), fun t => ?_⟩
  have h1 := basePoints_comp_baseChange (K := K) j ((basePoints F K T.toGrp).symm t)
  rw [hj, basePoints_comp_baseChange_innerIso, MulEquiv.apply_symm_apply] at h1
  exact h1.symm

/-- If `δ ∈ G(F)` is strongly regular and
`x δ x⁻¹ = δ₀` in `G(K)` for some `x ∈ G(K)` and `δ₀ ∈ G(F)`, then `δ₀` is strongly regular. The
centralizer of `δ₀` in `G(K)` is `x T(K) x⁻¹`, which is the group of `K`-points of the maximal
torus of `exists_isMaximalTorus_conj`. -/
theorem IsStronglyRegularPoint.of_conj [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    {δ δ₀ : affinePoints G (CommAlgCat.of F F)} (hδ : IsStronglyRegularPoint F K δ)
    (x : affinePoints G (CommAlgCat.of F K))
    (hx : x * GaloisPoint.extend F K G δ * x⁻¹ = GaloisPoint.extend F K G δ₀) :
    IsStronglyRegularPoint F K δ₀ := by
  obtain ⟨T, i, hi, hcent⟩ := hδ
  set e := GaloisPoint.extend F K G δ with he
  have hgal : ∀ σ : K ≃ₐ[F] K, x⁻¹ * GaloisPoint.conjugate F K G σ x ∈
      (affinePointsTarget T.toGrp i (CommAlgCat.of F K)).range := by
    intro σ
    set y := GaloisPoint.conjugate F K G σ x
    have hy : y * e * y⁻¹ = x * e * x⁻¹ := by
      have h := congrArg (GaloisPoint.conjugate F K G σ) hx
      rw [map_mul, map_mul, map_inv, he, GaloisPoint.conjugate_extend,
        GaloisPoint.conjugate_extend] at h
      rw [h, ← hx]
    apply (hcent _).1
    calc x⁻¹ * y * e = x⁻¹ * (y * e * y⁻¹) * y := by group
      _ = x⁻¹ * (x * e * x⁻¹) * y := by rw [hy]
      _ = e * (x⁻¹ * y) := by group
  obtain ⟨j, hj, hjx⟩ := exists_isMaximalTorus_conj i hi x hgal
  refine ⟨T, j, hj, fun g => ?_⟩
  rw [← hx]
  constructor
  · intro hg
    have hc : x⁻¹ * g * x * e = e * (x⁻¹ * g * x) := by
      calc x⁻¹ * g * x * e = x⁻¹ * (g * (x * e * x⁻¹)) * x := by group
        _ = x⁻¹ * ((x * e * x⁻¹) * g) * x := by rw [hg]
        _ = e * (x⁻¹ * g * x) := by group
    obtain ⟨t, ht⟩ := (hcent _).1 hc
    exact ⟨t, by rw [hjx t, ht]; group⟩
  · rintro ⟨t, rfl⟩
    have hc := (hcent _).2 ⟨t, rfl⟩
    rw [hjx t]
    calc x * affinePointsTarget T.toGrp i (CommAlgCat.of F K) t * x⁻¹ * (x * e * x⁻¹) =
        x * (affinePointsTarget T.toGrp i (CommAlgCat.of F K) t * e) * x⁻¹ := by group
      _ = x * (e * affinePointsTarget T.toGrp i (CommAlgCat.of F K) t) * x⁻¹ := by rw [hc]
      _ = x * e * x⁻¹ * (x * affinePointsTarget T.toGrp i (CommAlgCat.of F K) t * x⁻¹) := by
        group

end Langlands.Endoscopy.TransferFactor
