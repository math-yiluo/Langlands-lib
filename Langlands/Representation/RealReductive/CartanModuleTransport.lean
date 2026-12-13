import Langlands.Representation.RealReductive.ComplexCartanConjugacy
import Langlands.Representation.RealReductive.ZeroReductiveInnerType
import Langlands.Algebra.ComplexMatrixExponentialGeneration
import Langlands.Algebra.HarishChandra.CartanVermaTransport
import Langlands.Algebra.AdjointExponential

/-! # Simultaneous Cartan and finite-dimensional module transport -/

noncomputable section

open Langlands.Algebra Langlands.Algebra.LieEnvelopingEquiv
open scoped Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]

/-- A change of Cartan fixing the enveloping center and implemented on a representation. -/
structure CartanModuleTransport (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (H K : LieSubalgebra ℂ L) where
  e : L ≃ₗ⁅ℂ⁆ L
  map_eq : H.map e.toLieHom = K
  fixes : ∀ z, center (enveloping e) z = z
  T : V ≃ₗ[ℂ] V
  intertwines : ∀ X v, d (e X) (T v) = T (d X v)

namespace CartanModuleTransport

variable {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} {H K J : LieSubalgebra ℂ L}

private theorem enveloping_trans (e f : L ≃ₗ⁅ℂ⁆ L) (x : UniversalEnvelopingAlgebra ℂ L) :
    enveloping (e.trans f) x = enveloping f (enveloping e x) := by
  have h : (enveloping (e.trans f)).toAlgHom =
      (enveloping f).toAlgHom.comp (enveloping e).toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change enveloping (e.trans f) (UniversalEnvelopingAlgebra.ι ℂ X) = enveloping f (enveloping e (UniversalEnvelopingAlgebra.ι ℂ X))
    rw [enveloping_generator, enveloping_generator, enveloping_generator]; rfl
  exact DFunLike.congr_fun h x

private theorem enveloping_id (x : UniversalEnvelopingAlgebra ℂ L) :
    enveloping (LieEquiv.refl : L ≃ₗ⁅ℂ⁆ L) x = x := by
  have h : (enveloping (LieEquiv.refl : L ≃ₗ⁅ℂ⁆ L)).toAlgHom = AlgHom.id ℂ _ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    exact enveloping_generator LieEquiv.refl X
  exact DFunLike.congr_fun h x

def refl (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (H : LieSubalgebra ℂ L) : CartanModuleTransport d H H where
  e := (LieEquiv.refl : L ≃ₗ⁅ℂ⁆ L)
  map_eq := SetLike.coe_injective (Set.image_id (H : Set L))
  fixes z := Subtype.ext (enveloping_id z.val)
  T := LinearEquiv.refl ℂ V
  intertwines _ _ := rfl

def symm (A : CartanModuleTransport d H K) : CartanModuleTransport d K H where
  e := A.e.symm
  map_eq := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← A.map_eq] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      simpa using hz
    · intro hx
      refine ⟨A.e x, ?_, A.e.symm_apply_apply _⟩
      exact A.map_eq.le (show A.e x ∈ H.map A.e.toLieHom from ⟨x, hx, rfl⟩)
  fixes z := by
    have he : A.e.trans A.e.symm = (LieEquiv.refl : L ≃ₗ⁅ℂ⁆ L) := LieEquiv.ext A.e.symm_apply_apply
    have hz : enveloping A.e z.val = z.val := congrArg Subtype.val (A.fixes z)
    apply Subtype.ext
    change enveloping A.e.symm z.val = z.val
    simpa only [he, enveloping_id, hz] using (enveloping_trans A.e A.e.symm z.val).symm
  T := A.T.symm
  intertwines X v := by
    apply A.T.injective
    rw [← A.intertwines, A.e.apply_symm_apply, A.T.apply_symm_apply, A.T.apply_symm_apply]

def trans (A : CartanModuleTransport d H K) (B : CartanModuleTransport d K J) :
    CartanModuleTransport d H J where
  e := A.e.trans B.e
  map_eq := by
    refine Eq.trans ?_ ((congrArg (fun U : LieSubalgebra ℂ L => U.map B.e.toLieHom) A.map_eq).trans B.map_eq)
    ext x
    change x ∈ (B.e ∘ A.e) '' (H : Set L) ↔ x ∈ B.e '' (A.e '' (H : Set L))
    rw [Set.image_image]; rfl
  fixes z := by
    apply Subtype.ext
    change enveloping (A.e.trans B.e) z.val = z.val
    rw [enveloping_trans, show enveloping A.e z.val = z.val from congrArg Subtype.val (A.fixes z)]
    exact congrArg Subtype.val (B.fixes z)
  T := A.T.trans B.T
  intertwines X v := by
    change d (B.e (A.e X)) (B.T (A.T v)) = B.T (A.T (d X v))
    rw [B.intertwines, A.intertwines]

variable [FiniteDimensional ℂ L] [FiniteDimensional ℂ V]

attribute [local instance] AdjointEnd.normedRing AdjointEnd.normedAlgebra AdjointEnd.completeSpace

private theorem exp_intertwines (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (x : L) :
    ∃ T : V ≃ₗ[ℂ] V, ∀ X v, d (expAd L x X) (T v) = T (d X v) := by
  let : NormedAlgebra ℚ (Module.End ℂ V) := NormedAlgebra.restrictScalars ℚ ℂ _
  let u := (NormedSpace.isUnit_exp (d x)).unit
  let b := Module.finBasis ℂ (Module.End ℂ V)
  have he : LinearMap.mulLeftRight ℂ (u.val, u.inv) = expAd (Module.End ℂ V) (d x) := by
    apply (LinearMap.toMatrix b b).injective
    rw [toMatrix_expAd]
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using!
      toMatrix_conjugation_eq_prod_exp b u [d x] (by simp [u])
  refine ⟨LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ V u, fun X v => ?_⟩
  have h : u.val * d X * u.inv = d (expAd L x X) := by
    change LinearMap.mulLeftRight ℂ (u.val, u.inv) (d X) = _
    rw [he]
    exact LinearMap.congr_fun (expAd_comp_of_lie d.toLinearMap d.map_lie x) X
  change d (expAd L x X) (u.val v) = (u.val * d X) v
  rw [← h, ← Module.End.mul_apply, mul_assoc, u.inv_val, mul_one]

private theorem of_exp (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (x : L)
    (hx : (expAd L x) '' (H : Set L) = (K : Set L)) : Nonempty (CartanModuleTransport d H K) := by
  let b := Module.finBasis ℂ L
  obtain ⟨B, hB, hfix⟩ := exists_exp_ad_lift b x
  have hb : B.toLinearMap = expAd L x := (LinearMap.toMatrix b b).injective
    (hB.trans (toMatrix_expAd b x).symm)
  obtain ⟨u, _, hu⟩ := exists_mem_innerAutomorphismGroup_val_eq_expAd L x
  let E : L ≃ₗ⁅ℂ⁆ L :=
    { LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ L u with
      map_lie' := by
        intro X Y
        change u.val ⁅X,Y⁆ = ⁅u.val X, u.val Y⁆
        rw [hu, ← hb]
        exact B.map_lie X Y }
  have he : E.toLieHom = B := LieHom.ext fun y => LinearMap.congr_fun (hu.trans hb.symm) y
  obtain ⟨T, ht⟩ := exp_intertwines d x
  refine ⟨E, ?_, ?_, T, ?_⟩
  · apply SetLike.coe_injective
    change (↑u : Module.End ℂ L) '' (H : Set L) = _
    rwa [hu]
  · intro z
    apply Subtype.ext
    change LieEnvelopingEquiv.map E.toLieHom z.val = z.val
    rw [he]
    exact hfix z.val fun v => (Subalgebra.mem_center_iff.mp z.property v).symm
  · intro X v
    change d (u.val X) _ = _
    rw [hu, ht]

theorem nonempty (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (H K : LieSubalgebra ℂ L)
    [hH : H.IsCartanSubalgebra] [hK : K.IsCartanSubalgebra] : Nonempty (CartanModuleTransport d H K) := by
  have h := ExpCartanConjugate.of_isCartan H K
  clear hH hK
  unfold ExpCartanConjugate at h
  induction h with
  | rel H K h => obtain ⟨x, hx⟩ := h; exact of_exp d x hx
  | refl H => exact ⟨refl d H⟩
  | symm _ _ _ ih => exact ih.map symm
  | trans _ _ _ _ _ ih ij => exact ih.elim fun A => ij.map A.trans

end CartanModuleTransport
end Langlands.RealReductive
