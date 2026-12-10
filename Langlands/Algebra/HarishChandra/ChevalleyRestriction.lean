import Langlands.Algebra.HarishChandra.ChevalleyRestrictionStatement
import Langlands.Algebra.HarishChandra.ReductivePolynomialForm
import Langlands.Algebra.HarishChandra.ReductiveRootChart
import Langlands.Algebra.HarishChandra.RootChartPolynomial
import Langlands.Algebra.HarishChandra.SymmetricPolynomialCoordinates

/-! # Homogeneous Chevalley restriction for reductive Lie algebras -/

set_option autoImplicit false

noncomputable section

open LieAlgebra LieModule
open MvPolynomial

namespace Langlands.Algebra.HarishChandra

open LieRootChart SymmetricGrading SymmetricPolynomialCoordinates
open GenericRootArc RootArcLocalization IsLocalization

variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] {H : LieSubalgebra k L}

private theorem mem_rootReflectionGroup (α : H →ₗ[k] k) (h : H) (e f : L)
    (he : e ∈ weightSpace L (⇑α)) (hf : f ∈ weightSpace L (-⇑α))
    (hef : ⁅e, f⁆ = (h : L)) (hh : α h = 2) :
    ∃ s : rootReflectionGroup H, ∀ Λ, s.1 Λ = Λ - Λ h • α := by
  let t : (H →ₗ[k] k) →ₗ[k] (H →ₗ[k] k) :=
    LinearMap.id - (LinearMap.applyₗ (R := k) (M₂ := k) h).smulRight α
  have ht (Λ : H →ₗ[k] k) : t Λ = Λ - Λ h • α := rfl
  have hinv : Function.Involutive t := by
    intro Λ
    rw [ht, ht]
    ext z
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hh]
    ring
  let s := LinearEquiv.ofInvolutive t hinv
  exact ⟨⟨s, Subgroup.subset_closure ⟨α, h, e, f, he, hf, hef, hh, ht⟩⟩, ht⟩

private theorem form_comp_projection [Fintype ι] (A : CartanCoordinates H ι)
    (B : LinearMap.BilinForm k L) (hB : B.IsSymm)
    (hInv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆) (h : H) (x : L) :
    B x h = B (A.projection x : L) h := by
  classical
  have he : B.flip (h : L) =
      (B.flip (h : L)).comp (H.incl.toLinearMap.comp A.projection) := by
    apply A.basis.ext
    intro i
    change B (A.basis i) h = B (A.projection (A.basis i) : L) h
    by_cases hi : i ∈ A.roots
    · obtain ⟨y, hy⟩ := Function.ne_iff.mp
        (show (A.weights.weight i : H → k) ≠ 0 from fun e =>
          A.mem_roots.mp hi (LinearMap.ext (congrFun e)))
      have hbr : ⁅(h : L), (y : L)⁆ = 0 :=
        congrArg Subtype.val (A.decomposition.abelian.trivial h y)
      have hw : ⁅(y : L), A.basis i⁆ = A.weights.weight i y • A.basis i :=
        (mem_weightSpace _ _).mp (A.weights.mem i) y
      have hz := hInv (h : L) (y : L) (A.basis i)
      rw [hbr, map_zero, LinearMap.zero_apply, hw, map_smul, smul_eq_mul] at hz
      rw [A.projection_basis_root hi, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply,
        hB.eq (A.basis i) h]
      exact (mul_eq_zero.mp hz.symm).resolve_left hy
    · rw [A.projection_basis_cartan hi]
  exact DFunLike.congr_fun he x

private theorem hasReflectionCharts [CharZero k] [IsAlgClosed k] [FiniteDimensional k L]
    [Fintype ι] [DecidableEq ι] [H.IsCartanSubalgebra] (A : CartanCoordinates H ι)
    (B : LinearMap.BilinForm k L) (hB : B.IsSymm)
    (hInv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (q : SymmetricAlgebra k H) (Q : MvPolynomial ι k)
    (hq : ∀ (s : rootReflectionGroup H) (Λ : H →ₗ[k] k),
      SymmetricAlgebra.lift (s.1 Λ) q = SymmetricAlgebra.lift Λ q)
    (heval : ∀ v : ι → k, Q.eval v = SymmetricAlgebra.lift
      ((B.flip (A.projection (A.basis.equivFun.symm v) : L)).comp H.incl.toLinearMap) q) :
    A.toData.HasReflectionCharts Q := by
  intro i hi
  obtain ⟨j, R, h, hR, hneg, hh⟩ := A.exists_rootPair hi
  let a := A.weights.weight i
  let e := A.basis i
  let f := (R.scale : k) • A.basis j
  have hef : ⁅e, f⁆ = (h : L) := R.bracket.trans hR
  have hf : f ∈ weightSpace L (-⇑a) := by
    have h' : f ∈ weightSpace L (⇑(A.weights.weight j)) :=
      (weightSpace L (⇑(A.weights.weight j))).smul_mem _ (A.weights.mem j)
    rw [hneg] at h'
    exact h'
  obtain ⟨s, hs⟩ := mem_rootReflectionGroup a h e f (A.weights.mem i) hf hef hh
  have hpair (y : H) : B (h : L) y = a y * B e f := by
    have h' : ⁅(y : L), f⁆ = -(a y) • f := (mem_weightSpace _ _).mp hf y
    rw [← hef, hInv, ← lie_skew, h', neg_smul, neg_neg, map_smul, smul_eq_mul]
  have href (y : H) :
      (B.flip ((y - a y • h : H) : L)).comp H.incl.toLinearMap =
        s.1 ((B.flip (y : L)).comp H.incl.toLinearMap) := by
    rw [hs]
    ext z
    change B (z : L) ((y : L) - a y • (h : L)) = B (z : L) y - B (h : L) y * a z
    simp only [map_sub, map_smul, smul_eq_mul]
    rw [hB.eq (z : L) h, hpair z, hpair y]
    ring
  refine ⟨j, R, fun l hl => A.not_associated_rootFactor R hneg hl, ?_⟩
  intro v
  have hcoord : (RingHom.id k) ∘ (A.toData.basis.repr R.coroot : ι → k) =
      A.basis.equivFun (h : L) := by
    rw [hR]
    rfl
  have hv : A.projection (A.basis.equivFun.symm
      (RankOneSlice.reflection (RingHom.id k) (A.toData.weight i)
        (A.toData.basis.repr R.coroot) v)) =
      A.projection (A.basis.equivFun.symm v) - a (A.projection (A.basis.equivFun.symm v)) • h := by
    rw [RankOneSlice.reflection, hcoord]
    change A.projection (A.basis.equivFun.symm
      (v - RankOneSlice.linearForm (RingHom.id k) (A.weightCoords i) v •
        A.basis.equivFun (h : L))) = _
    rw [A.linearForm_weightCoords, map_sub, map_smul, A.basis.equivFun.symm_apply_apply,
      map_sub, map_smul, A.projection_eq]
  rw [heval, heval, hv, href]
  exact hq s _

/-- Every homogeneous Weyl-invariant polynomial on a reductive Cartan
extends to a homogeneous adjoint-invariant polynomial. -/
theorem chevalleyRestriction : ChevalleyRestrictionStatement := by
  classical
  intro k _ _ _ L _ _ _ _ H hH π hπ hnπ d q hq hW
  obtain ⟨n, ⟨b⟩⟩ := (cartanRootDecomposition H).exists_weightBasis
  let A : CartanCoordinates H (Fin n) := ⟨b, cartanRootDecomposition H, π, hπ, hnπ⟩
  let D := A.toData
  obtain ⟨B, τ, hB, hSym, hInv, hτ, hSep⟩ := exists_invariantForm_and_centerProjection
    (k := k) (L := L)
  let e := formEquiv A.basis B hB
  let j := SymmetricAlgebra.lift ((SymmetricAlgebra.ι k L).comp H.incl.toLinearMap)
  let Q := e (j q)
  have hQ : Q.IsHomogeneous d := by
    apply isHomogeneous_equivMvPolynomial
    rw [mem_homogeneousSpan_iff]
    change component k L d (j q) = j q
    rw [show component k L d (j q) = j (component k H d q)
      from component_lift k H H.incl.toLinearMap d q, (mem_homogeneousSpan_iff k H d q).mp hq]
  have hQeval (v : Fin n → k) :
      Q.eval v = SymmetricAlgebra.lift
        ((B.flip (π (A.basis.equivFun.symm v) : L)).comp H.incl.toLinearMap) q := by
    change (e (j q)).eval v = _
    rw [eval_formEquiv]
    let y := A.basis.equivFun.symm v
    have he : (SymmetricAlgebra.lift (B.flip y)).comp j =
        SymmetricAlgebra.lift ((B.flip (π y : L)).comp H.incl.toLinearMap) := by
      apply SymmetricAlgebra.algHom_ext
      ext x
      change SymmetricAlgebra.lift (B.flip y) (j (SymmetricAlgebra.ι k H x)) =
        SymmetricAlgebra.lift ((B.flip (π y : L)).comp H.incl.toLinearMap)
          (SymmetricAlgebra.ι k H x)
      simp only [j, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
      change B (x : L) y = B (x : L) (π y : L)
      rw [hSym.eq (x : L) y, form_comp_projection A B hSym hInv x y]
      exact hSym.eq (π y : L) x
    exact AlgHom.congr_fun he q
  have hCharts : D.HasReflectionCharts Q := hasReflectionCharts A B hSym hInv q Q hW hQeval
  let U := MvPolynomial (Fin n) k
  let S := Localization.Away (denominator D.matrix D.roots D.roots)
  let : Algebra k S := Algebra.compHom S (MvPolynomial.C : k →+* U)
  let : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ k)
  let F := algebraMap U S
  obtain ⟨z, hz, _⟩ := D.existsUnique_chart F D.roots D.nodup (fun _ hi => hi)
    (Away.algebraMap_isUnit (S := S) (denominator D.matrix D.roots D.roots))
  obtain ⟨P, hP, hIdentity⟩ := D.exists_homogeneousPolynomial τ hτ hSep Q hQ hCharts hz
  let p := e.symm P
  refine ⟨p, symm_mem_homogeneousSpan _ hP, ?_, ?_⟩
  · intro x
    have hd := D.adjointDerivation_eq_zero τ hτ hSep Q P hz hIdentity x
    have he := adjointDerivation_formEquiv D B hB hInv x p
    change D.adjointDerivation x (e p) =
      -e (SymmetricDerivation.induced (LieAlgebra.ad k L x) p) at he
    rw [show e p = P from e.apply_symm_apply P, hd] at he
    apply e.injective
    exact (neg_eq_zero.mp he.symm).trans e.map_zero.symm
  · let β := SymmetricAlgebra.lift ((SymmetricAlgebra.ι k H).comp π)
    have hEval (h : H) :
        SymmetricAlgebra.lift ((B.flip (h : L)).comp H.incl.toLinearMap) (β p) =
          SymmetricAlgebra.lift ((B.flip (h : L)).comp H.incl.toLinearMap) q := by
      let v := A.basis.equivFun (h : L)
      have hm := D.eval_eq_on_cartan Q P hz hIdentity v (fun _ hi => A.repr_cartan hi h)
      have hleft : (SymmetricAlgebra.lift ((B.flip (h : L)).comp H.incl.toLinearMap)).comp β =
          SymmetricAlgebra.lift (B.flip (h : L)) := by
        apply SymmetricAlgebra.algHom_ext
        ext x
        change SymmetricAlgebra.lift ((B.flip (h : L)).comp H.incl.toLinearMap)
            (β (SymmetricAlgebra.ι k L x)) = SymmetricAlgebra.lift (B.flip (h : L))
              (SymmetricAlgebra.ι k L x)
        simp only [β, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
        exact (form_comp_projection A B hSym hInv h x).symm
      have hp : (e p).eval v = P.eval v := by rw [e.apply_symm_apply]
      rw [eval_formEquiv, A.basis.equivFun.symm_apply_apply] at hp
      have hq' := hQeval v
      rw [A.basis.equivFun.symm_apply_apply, hπ] at hq'
      exact (AlgHom.congr_fun hleft p).trans (hp.trans (hm.trans hq'))
    let BH := B.comp H.incl.toLinearMap H.incl.toLinearMap
    have hNondegLeft (h : H) (hh : ∀ z : H, BH h z = 0) : h = 0 := by
      apply Subtype.ext
      apply hB.1
      intro z
      rw [hSym.eq (h : L) z, form_comp_projection A B hSym hInv h z, hSym.eq (π z : L) h]
      exact hh (π z)
    have hBH : BH.Nondegenerate := ⟨hNondegLeft, fun h hh => hNondegLeft h fun z =>
      (hSym.eq (h : L) z).trans (hh z)⟩
    change β p = q
    let bH := Module.finBasis k H
    apply (formEquiv bH BH hBH).injective
    apply MvPolynomial.funext
    intro v
    rw [eval_formEquiv, eval_formEquiv]
    exact hEval (bH.equivFun.symm v)

end Langlands.Algebra.HarishChandra
