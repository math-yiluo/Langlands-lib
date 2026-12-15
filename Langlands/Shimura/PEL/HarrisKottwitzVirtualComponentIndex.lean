import Langlands.Shimura.PEL.HarrisKottwitzVirtualQuadraticImage
import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittIndex
import Langlands.Shimura.PEL.HarrisKottwitzCotangentReduction

/-! # Determinant orders on components of an integral Dieudonné module -/
noncomputable section
open Module Polynomial
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "ρ" => WittVector.constantCoeff (p := p) (R := k)
local notation "ι" => algebraMap W (FractionRing W)
private local instance : RingHomSurjective (σ).toRingHom := ⟨(σ).surjective⟩

variable {I : Type*} [Fintype I] [DecidableEq I] {U V : Type*}
    [AddCommGroup U] [Module (WittVector p k) U] [AddCommGroup V] [Module (WittVector p k) V]

/-- Integral matrix of a Frobenius-semilinear map in source and target bases. -/
def frobeniusMatrix (b : Basis I W U) (d : Basis I W V) (φ : U →ₛₗ[(σ).toRingHom] V) :
    Matrix I I W := Matrix.of fun i j => d.repr (φ (b j)) i

theorem frobeniusMatrix_order (b : Basis I W U) (d : Basis I W V)
    (φ : U →ₛₗ[(σ).toRingHom] V) (hi : Function.Injective φ) :
    (frobeniusMatrix b d φ).det ≠ 0 ∧
      wittOrder p k (ι (frobeniusMatrix b d φ).det) =
        (Module.length W (V ⧸ LinearMap.range φ)).toNat := by
  let ψ := b.constr W fun i => φ (b i)
  let e : U ≃ U := (b.equivFun.toEquiv.trans (Equiv.piCongrRight fun _ => (σ).toEquiv)).trans
    b.equivFun.symm.toEquiv
  have he (x : U) : ψ (e x) = φ x := by
    unfold ψ
    rw [Basis.constr_apply_fintype]
    conv_rhs => rw [← b.sum_repr x, map_sum]
    simp only [e, Equiv.trans_apply, LinearEquiv.coe_toEquiv, LinearEquiv.apply_symm_apply,
      Equiv.piCongrRight_apply, Basis.equivFun_apply, map_smulₛₗ]
    rfl
  have hψ : Function.Injective ψ := by
    intro x y h
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨c,rfl⟩ := e.surjective y
    rw [he, he] at h
    rw [hi h]
  have hr : LinearMap.range ψ = LinearMap.range φ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := e.surjective y
      exact ⟨z,(he z).symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨e y,he y⟩
  have hm : frobeniusMatrix b d φ = LinearMap.toMatrix b d ψ := by
    ext i j
    simp [frobeniusMatrix, LinearMap.toMatrix_apply, ψ]
  rw [hm, ← hr]
  exact wittOrder_matrix_eq_index p k b d ψ hψ

namespace CrystalPeriod
variable (M : DieudonneModule p k)
set_option quotPrecheck false
local notation "q" => (LinearMap.range M.F).mkQ

theorem injectiveF : Function.Injective M.F := by
  intro x y h
  have hv := congrArg M.V h
  rw [M.VF, M.VF] at hv
  exact smul_right_injective _ (WittVector.p_nonzero p k) hv

variable {M} (f : End (WittVector p k) M.X)
    {c a b : WittVector p k}

/-- Frobenius from a component to its conjugate under the Witt automorphism. -/
def componentF (hf : ∀ x, f (M.F x) = M.F (f x)) (hs : (σ) c = a) :
    f.eigenspace c →ₛₗ[(σ).toRingHom] f.eigenspace a :=
  (M.F.domRestrict (f.eigenspace c)).codRestrict _ fun x => by
    rw [End.mem_eigenspace_iff, LinearMap.domRestrict_apply, hf,
      End.mem_eigenspace_iff.mp x.property, map_smulₛₗ]
    exact congrArg (· • M.F x.val) hs

variable (T : End k (Dual k M.FrobeniusQuotient))

private theorem reduction (ht : ∀ l x, T l ((q) x) = l ((q) (f x))) :
    DualReduction (ρ) f (q) T :=
  ⟨Submodule.mkQ_surjective _, WittVector.constantCoeff_surjective p, quotient_smul M, ht⟩

variable [Module.Finite k M.FrobeniusQuotient]

theorem componentF_length (hf : ∀ x, f (M.F x) = M.F (f x)) (hs : (σ) c = a)
    (ht : ∀ l x, T l ((q) x) = l ((q) (f x))) (H : QuadraticOperator f a b)
    {m n : ℕ} (hc : T.charpoly = (X - C ((ρ) a)) ^ m * (X - C ((ρ) b)) ^ n) :
    Module.length W (f.eigenspace a ⧸ LinearMap.range (componentF f hf hs)) = m := by
  let D := reduction f T ht
  let : Algebra W k := (ρ).toAlgebra
  let : IsScalarTower W k M.FrobeniusQuotient := by
    constructor
    intro r s v
    change ((ρ) r * s) • v = r • s • v
    rw [mul_smul, quotient_smul]
  let S := D.imageSpace a
  let g : f.eigenspace a →ₗ[W] S :=
    { toFun := fun x => ⟨(q) x.val, x.val, x.property, rfl⟩
      map_add' := fun x y => Subtype.ext (map_add (q) x.val y.val)
      map_smul' := fun r x => Subtype.ext (map_smul (q) r x.val) }
  have hg : Function.Surjective g := by
    rintro ⟨v,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩, rfl⟩
  have hk : LinearMap.range (componentF f hf hs) = LinearMap.ker g := by
    ext x
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change _ ↔ (q) x.val = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,rfl⟩
    · rintro ⟨y,hy⟩
      have hy' : y ∈ f.eigenspace c := by
        rw [End.mem_eigenspace_iff]
        apply injectiveF M
        rw [← hf, map_smulₛₗ, hy, End.mem_eigenspace_iff.mp x.property]
        exact congrArg (· • x.val) hs.symm
      exact ⟨⟨y,hy'⟩, Subtype.ext hy⟩
  have hρ : Function.Surjective (algebraMap W k) := D.scalars
  rw [hk, (g.quotKerEquivOfSurjective hg).length_eq, Module.length_eq_of_surjective hρ,
      Module.length_eq_finrank, D.image_finrank H hc]

theorem componentF_order (hf : ∀ x, f (M.F x) = M.F (f x)) (hs : (σ) c = a)
    (ht : ∀ l x, T l ((q) x) = l ((q) (f x))) (H : QuadraticOperator f a b)
    {m n : ℕ} (hc : T.charpoly = (X - C ((ρ) a)) ^ m * (X - C ((ρ) b)) ^ n)
    (u : Basis I W (f.eigenspace c)) (v : Basis I W (f.eigenspace a)) :
    (frobeniusMatrix u v (componentF f hf hs)).det ≠ 0 ∧
      wittOrder p k (ι (frobeniusMatrix u v (componentF f hf hs)).det) = m := by
  have hi : Function.Injective (componentF f hf hs) :=
    fun _ _ h => Subtype.ext (injectiveF M (congrArg Subtype.val h))
  have ho := frobeniusMatrix_order u v _ hi
  rw [componentF_length f T hf hs ht H hc, ENat.toNat_natCast] at ho
  exact ho

end CrystalPeriod
end Langlands.Shimura.PEL.KottwitzPointCount
