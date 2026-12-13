import Langlands.AlgebraicGeometry.GroupoidCoactionInvariantRadical
import Langlands.Geometry.FormalGroup.DieudonneCovectorGroupScheme
import Langlands.Geometry.FormalGroup.DieudonneCovectorVerschiebungKernel
import Mathlib.Algebra.CharP.Reduced
import Mathlib.RingTheory.FiniteLength

/-! # Finite length from the Verschiebung filtration -/

noncomputable section

namespace Langlands.DieudonneCovectors

section Semilinear

variable {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module S N]

private theorem finiteLength_of_semilinear_injective {σ : R →+* S} [RingHomSurjective σ]
    (f : M →ₛₗ[σ] N) (hf : Function.Injective f) (hN : IsFiniteLength S N) :
    IsFiniteLength R M := by
  have hr := hN.of_injective (Submodule.subtype_injective (LinearMap.range f))
  have hbij : Function.Bijective f.rangeRestrict :=
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.surjective_rangeRestrict⟩
  rw [isFiniteLength_iff_isNoetherian_isArtinian] at hr ⊢
  exact ⟨(f.rangeRestrict.isNoetherian_iff_of_bijective hbij).mpr hr.1,
    (f.rangeRestrict.isArtinian_iff_of_bijective hbij).mpr hr.2⟩

variable {τ : R →+* R} (f : M →ₛₗ[τ] M)

/-- The kernel filtration of an iterated semilinear endomorphism. -/
def kernelFiltration : ℕ → Submodule R M
  | 0 => ⊥
  | n + 1 => (kernelFiltration n).comap f

theorem mem_kernelFiltration_iff (n : ℕ) (x : M) :
    x ∈ kernelFiltration f n ↔ (f^[n]) x = 0 := by
  induction n generalizing x with
  | zero => simp [kernelFiltration]
  | succ n ih =>
    change f x ∈ kernelFiltration f n ↔ (f^[n + 1]) x = 0
    rw [ih, Function.iterate_succ_apply]

private def filtrationMap (n : ℕ) :
    kernelFiltration f (n + 1) →ₛₗ[τ] kernelFiltration f n :=
  (f.comp (kernelFiltration f (n + 1)).subtype).codRestrict _ (fun x => x.property)

theorem finiteLength_kernelFiltration [RingHomSurjective τ]
    (h : IsFiniteLength R (LinearMap.ker f)) (n : ℕ) :
    IsFiniteLength R (kernelFiltration f n) := by
  induction n with
  | zero =>
    change IsFiniteLength R (⊥ : Submodule R M)
    exact IsFiniteLength.of_subsingleton
  | succ n ih =>
    let g := filtrationMap f n
    let i : LinearMap.ker g →ₗ[R] LinearMap.ker f :=
      ((kernelFiltration f (n + 1)).subtype.comp (LinearMap.ker g).subtype).codRestrict _
        (fun x => congrArg Subtype.val x.property)
    have hi : Function.Injective i := by
      intro x y he
      have hv : (x.val : M) = y.val := congrArg (fun z : LinearMap.ker f => z.val) he
      exact Subtype.ext (Subtype.ext hv)
    have hk := h.of_injective hi
    let gq := (LinearMap.ker g).liftQ g le_rfl
    have hgq : Function.Injective gq :=
      LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
    have hq := finiteLength_of_semilinear_injective gq hgq ih
    rw [isFiniteLength_iff_isNoetherian_isArtinian] at hk hq ⊢
    exact ⟨(isNoetherian_iff_submodule_quotient (LinearMap.ker g)).mpr ⟨hk.1, hq.1⟩,
      (isArtinian_iff_submodule_quotient (LinearMap.ker g)).mpr ⟨hk.2, hq.2⟩⟩

end Semilinear

section Covector

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (A : Type*) [CommRing A] [Bialgebra k A] [CharP A p] [Module.Finite k A]

local notation "W" => WittVector p k
local notation "M" => primitives p k A
local notation "F" => frobenius p k A
local notation "V" => verschiebung p k A

attribute [local instance] primitiveElementsWittModule

local instance constantCoeffSurjective :
    RingHomSurjective (WittVector.constantCoeff : W →+* k) :=
  ⟨fun a => ⟨WittVector.mk p (fun _ => a), rfl⟩⟩

theorem finiteLength_verschiebungKernel : IsFiniteLength W (LinearMap.ker V) := by
  let e : primitiveElements k A →ₛₗ[(WittVector.constantCoeff : W →+* k)] primitiveElements k A :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h : IsFiniteLength k (primitiveElements k A) := by
    rw [isFiniteLength_iff_isNoetherian_isArtinian]
    exact ⟨inferInstance, inferInstance⟩
  exact (verschiebungKernelEquiv k A p).isFiniteLength
    (finiteLength_of_semilinear_injective e Function.injective_id h)

local instance inverseFrobeniusSurjective :
    RingHomSurjective (WittVector.frobeniusEquiv p k).symm.toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).symm.surjective⟩

/-- A finite-dimensional coordinate algebra whose primitive covectors have
nilpotent Verschiebung gives a Witt module of finite length. -/
theorem finiteLength_of_nilpotent_verschiebung (n : ℕ) (hn : ∀ x : M, (V^[n]) x = 0) :
    IsFiniteLength W M := by
  have htop : kernelFiltration V n = ⊤ :=
    eq_top_iff.mpr fun x _ => (mem_kernelFiltration_iff V n x).mpr (hn x)
  have h := finiteLength_kernelFiltration V (finiteLength_verschiebungKernel p k A) n
  rw [htop] at h
  exact Submodule.topEquiv.isFiniteLength h

omit [Module.Finite k A] in
theorem frobenius_injective_of_isReduced [IsReduced A] : Function.Injective F := by
  intro x y he
  apply Subtype.ext
  apply WittCovector.Full.ext
  intro i
  have h := congrArg (fun z : M => z.val.coeff i) he
  rw [frobenius_val, frobenius_val, WittCovector.Full.frobenius_coeff,
    WittCovector.Full.frobenius_coeff] at h
  exact frobenius_inj A p h

omit [Module.Finite k A] in
theorem verschiebung_iterate_eq_zero_of_isReduced [IsReduced A] (n : ℕ) (x : M)
    (hx : (p : W) ^ n • x = 0) : (V^[n]) x = 0 := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    apply frobenius_injective_of_isReduced p k A
    rw [map_zero, map_smulₛₗ, map_pow, map_natCast, frobenius_verschiebung,
      ← Nat.cast_smul_eq_nsmul W p x, smul_smul, ← pow_succ]
    exact hx

/-- A reduced finite coordinate bialgebra with \(p\)-power torsion primitive
covectors has a finite-length primitive Witt module. -/
theorem finiteLength_of_isReduced [IsReduced A] (n : ℕ) (hn : ∀ x : M, (p : W) ^ n • x = 0) :
    IsFiniteLength W M :=
  finiteLength_of_nilpotent_verschiebung p k A n
    (fun x => verschiebung_iterate_eq_zero_of_isReduced p k A n x (hn x))

end Covector

section FiniteGroup

open _root_.AlgebraicGeometry CategoryTheory Opposite
open GroupScheme.AffineCoordinates GroupScheme.Cartier.FiniteDual

universe u

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
variable (G : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]

/-- A geometric annihilator acts by the same scalar on primitive covectors. -/
theorem pow_smul_eq_zero_of_group_nsmul_eq_zero (n : ℕ) (hn : p ^ n • 𝟙 G = 0)
    (x : ofGroupScheme p k G) : (p : WittVector p k) ^ n • x = 0 := by
  have h := congrArg (pullbackHom p k (G := G) (H := G)) hn
  rw [map_nsmul, map_zero, pullbackHom_apply, pullbackCovector_id] at h
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  simpa only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply] using
    LinearMap.congr_fun h x

attribute [local instance] coordinateCharP

/-- The primitive Witt module of a finite étale group killed by a power of
`p` has finite length. -/
theorem finiteLength_of_finiteEtale_groupScheme [IsFinite G.X.hom] [Etale G.X.hom]
    (n : ℕ) (hn : p ^ n • 𝟙 G = 0) : IsFiniteLength (WittVector p k) (ofGroupScheme p k G) := by
  let A := hopfAlgebra G.toGrp
  let T := (hopfSpec (CommRingCat.of k)).obj (op A)
  let : Etale T.X.hom := by
    let e := (Over.forget _).mapIso ((Grp.forget _).mapIso (hopfSpecIso G.toGrp))
    let : IsIso (hopfSpecIso G.toGrp).hom.hom.hom.left := by
      change IsIso e.hom
      infer_instance
    change Etale ((hopfSpec (CommRingCat.of k)).obj (op A)).X.hom
    rw [hopfSpec_hom_eq G.toGrp]
    infer_instance
  let : AlgebraicGeometry.IsReduced T.X.left :=
    AlgebraicGeometry.EtaleReduced.isReduced_of_etale_to_field k T.X.hom
  let : _root_.IsReduced A := (_root_.AlgebraicGeometry.affine_isReduced_iff (CommRingCat.of A)).mp
    (inferInstance : AlgebraicGeometry.IsReduced T.X.left)
  let : Module.Finite k A := hopfAlgebra_finite G.toGrp
  exact finiteLength_of_isReduced p k A n (pow_smul_eq_zero_of_group_nsmul_eq_zero p k G n hn)

end FiniteGroup

end Langlands.DieudonneCovectors
