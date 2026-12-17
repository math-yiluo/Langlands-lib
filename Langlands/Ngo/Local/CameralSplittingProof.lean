import Langlands.Ngo.Local.CameralSplitting
import Langlands.Ngo.Local.TameFactorizationProof
import Langlands.LocalField.TameLaurentGenerator
import Langlands.Ngo.Local.MonodromyProof
import Langlands.Ngo.GoodCharacteristicProof

/-! # The tame field and its cameral branch -/

noncomputable section

namespace Langlands.Ngo.Local

open scoped TensorProduct
open CommutativeAlgebra.NormalizedCover Langlands.LocalField.TameLaurent

universe u v z

section

variable {R F C : Type u} [CommRing R] [Field F] [Algebra R F] [CommRing C]
    [Algebra R C] [Module.Finite R C] {L : Type v} [Field L] [Algebra F L]
    [Algebra R L] [IsScalarTower R F L] (r : algebra R F C →ₐ[R] integralClosure R L)

theorem genericBranch_tmul (a : F) (b : C) :
    genericBranch r (a ⊗ₜ[R] b) = algebraMap F L a * (r (pullback R F C b) : L) := rfl

theorem genericBranch_integral (hinj : Function.Injective (generic R F C))
    (z : algebra R F C) : (r z : L) = genericBranch r z := by
  let j := Algebra.TensorProduct.lTensor (S := F) F (pullback R F C)
  have he (t : F ⊗[R] C) : generic R F C (j t) = t :=
    DFunLike.congr_fun (generic_pullback R F C) t
  have hz : j z = 1 ⊗ₜ[R] z := by
    apply hinj
    rw [he]
    simp [generic, ← Algebra.TensorProduct.one_def]
  let v := Algebra.TensorProduct.lift (Algebra.ofId F L) ((integralClosure R L).val.comp r)
    (fun _ _ => Commute.all _ _)
  have ht (t : F ⊗[R] C) : v (j t) = genericBranch r t := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  rw [← ht, hz]
  change _ = algebraMap F L 1 * (r z : L)
  rw [map_one, one_mul]

private theorem branch_equivariant {W : Type z} [Group W] (ρ : W →* (C →ₐ[R] C))
    (w : W) (σ : L ≃ₐ[F] L) (h : ∀ b, σ (r b) = (r (action F ρ w b) : L))
    (t : F ⊗[R] C) : σ (genericBranch r t) = genericBranch r (genericAction F ρ w t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    change σ (genericBranch r (a ⊗ₜ[R] b)) = genericBranch r (a ⊗ₜ[R] (ρ w b))
    rw [genericBranch_tmul, genericBranch_tmul, map_mul, σ.commutes, h, action_pullback]
  | add a b ha hb => simp only [map_add, ha, hb]

end

private theorem tame_field {K : Type u} [Field K] [IsAlgClosed K] {W : Type v}
    [Group W] [Finite W] (π : Inertia K →* W) (hw : (Nat.card W : K) ≠ 0)
    (ho : IsOpen (π.ker : Set (Inertia K))) :
    ∃ _ : FiniteDimensional (LaurentSeries K) (monodromyField π),
    ∃ _ : IsGalois (LaurentSeries K) (monodromyField π),
      Function.Surjective (branchGalois π) ∧
      ∃ (c : Coordinates K (monodromyField π)) (ζ : Kˣ) (g : Inertia K),
        IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) (monodromyField π)) ∧
          IsGenerator c ζ (branchGalois π g) := by
  obtain ⟨_, he, hfd, hrank, _⟩ := tameFactorization K W hw π ho
  let n := Module.finrank (LaurentSeries K) (monodromyField π)
  have hn : (n : K) ≠ 0 := by rwa [show n = Nat.card π.range from hrank]
  have : NeZero (n : K) := ⟨hn⟩
  have hn' : n ≠ 0 := Module.finrank_pos.ne'
  have : NeZero n := ⟨hn'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  obtain ⟨c⟩ := coordinates K (monodromyField π) hn
  obtain ⟨hg, σ, hσ⟩ := generator c ζ hζ
  have hsurj : Function.Surjective (branchGalois π) :=
    AlgEquiv.restrictNormalHom_surjective (GeometricClosure K)
  obtain ⟨g, h⟩ := hsurj σ
  refine ⟨hfd, hg, hsurj, c,
    Units.mk0 ζ (hζ.ne_zero hn'), g, hζ, ?_⟩
  rw [h]
  exact hσ

private theorem orbit_injective {F : Type*} [Field F] {Ω : Type*} [Field Ω] [Algebra F Ω]
    {K : Type*} [Field K] [Algebra K Ω] {A : Type*} [CommRing A] [Algebra K A]
    {W : Type*} [Group W] {ρ : W →* (A →ₐ[K] A)} {x : A →ₐ[K] Ω}
    (h : HasFreeOrbit F ρ x) {g w : W} (hw : ∀ a, x (ρ g a) = x (ρ w a)) : g = w := by
  have hs (a : A) : (1 : Gal(Ω/F)) (x a) = x (ρ (w * g⁻¹) a) := by
    change x a = _
    simpa only [← AlgHom.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgHom.one_apply]
      using hw (ρ g⁻¹ a)
  have he : w * g⁻¹ = 1 := (h 1).unique hs (fun a => by rw [map_one]; rfl)
  exact (mul_inv_eq_one.mp he).symm

set_option maxHeartbeats 1200000 in
theorem cameralSplitting : CameralSplittingStatement.{u,v,z} := by
  intro K _ _ ι _ X Y _ _ _ _ _ _ P _ b hb x h π
  obtain ⟨hw, hunit⟩ := weylOrderUnit K ι X Y P b hb
  obtain ⟨hfd, hg, hsurj, hrot⟩ := tame_field π hunit.ne_zero (isOpen_ker_monodromy h)
  refine ⟨hfd, hg, hsurj, hrot, ?_⟩
  intro a _ r hr hn y ρ
  refine ⟨genericBranch_integral r hn, ?_, ?_⟩
  · intro g w heq
    apply orbit_injective h
    intro f
    have he := DFunLike.congr_fun heq (1 ⊗ₜ[PowerSeries K] cameralFunction a f)
    change genericBranch r (1 ⊗ₜ[PowerSeries K] cameralFunction a (toralAction K P g f)) =
      genericBranch r (1 ⊗ₜ[PowerSeries K] cameralFunction a (toralAction K P w f)) at he
    rw [genericBranch_tmul, genericBranch_tmul, map_one, one_mul, one_mul] at he
    exact (hr.2.1 _).symm.trans ((congrArg Subtype.val he).trans (hr.2.1 _))
  · intro i
    refine branch_equivariant r (cameralAction a) (π i) (branchGalois π i) ?_
    intro z
    exact Subtype.ext ((AlgEquiv.restrictNormalHom_apply (monodromyField π) i (r z)).trans
      (hr.2.2.1 i z))

end Langlands.Ngo.Local
