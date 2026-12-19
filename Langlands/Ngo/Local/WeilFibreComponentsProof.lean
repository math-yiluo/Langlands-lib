import Langlands.Ngo.Local.WeilFibreComponents
import Langlands.Ngo.Local.FixedTorusComponentsProof
import Langlands.Ngo.Local.ImageDualProof
import Langlands.GroupScheme.FixedWeil.EquivariantRootsProof
import Langlands.GroupScheme.FixedWeil.NormComponentsProof

/-! # The branch criterion via roots and the orbit product -/

noncomputable section
universe u v w

namespace Langlands.Ngo.Local

open _root_.CategoryTheory GroupScheme Multiplicative Representation
open scoped TensorProduct

variable {K X : Type u} [Field K] [AddCommGroup X]

private theorem rootOfNeutral [IsAlgClosed K] [Module.Finite ℤ X]
    {I : Type w} [Group I] (α : Representation ℤ I X) (q : fixedDualPoints α K)
    (hq : fixedTorusSpecPoint α q ∈ connectedComponent (fixedTorusSpecPoint α (1 : fixedDualPoints α K)))
    (n : ℕ) (hn : 0 < n) : ∃ χ : fixedDualPoints α K, χ ^ n = q := by
  have : Module.Finite ℤ α.Coinvariants := Module.Finite.of_surjective
    (Coinvariants.mk α) (Coinvariants.mk_surjective α)
  let e := coinvariantDualEquiv α K
  let f : α.Coinvariants →+ α.Coinvariants := n • AddMonoidHom.id _
  unfold fixedTorusSpecPoint at hq
  rw [map_one, diagonalPoint_neutral_iff] at hq
  have hf (m) (hm : m ∈ f.ker) : e.symm q (ofAdd m) = 1 := by
    exact hq m (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, hm⟩)
  obtain ⟨ψ, hψ⟩ := ((imageDual f).2.2 K (e.symm q)).mp hf
  refine ⟨e ψ, ?_⟩
  rw [← map_pow, ← e.apply_symm_apply q, ← hψ]
  apply congrArg e
  apply MonoidHom.ext
  intro m
  change ψ m ^ n = ψ (ofAdd (n • m.toAdd))
  rw [ofAdd_nsmul, ofAdd_toAdd, map_pow]

variable {C : Type u} [CommRing C] [Algebra K C] {W : Type v} [Group W]
  (ρ : W →* (C →ₐ[K] C)) (τ : W →* (X ≃ₗ[ℤ] X)) (p : C →ₐ[K] K)

private theorem ridAct (w : W) (z : C ⊗[K] K) :
    Algebra.TensorProduct.rid K K C (FixedWeil.act ρ (CommAlgCat.of (CommRingCat.of K) K) w z) =
      ρ w (Algebra.TensorProduct.rid K K C z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c a =>
    change Algebra.TensorProduct.rid K K C ((ρ w c) ⊗ₜ[K] a) = _
    rw [Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.rid_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem ridBranch (z : C ⊗[K] K) :
    p (Algebra.TensorProduct.rid K K C z) = branchPoint p K z := by
  induction z using TensorProduct.inductionOn with
  | tmul c a =>
    rw [Algebra.TensorProduct.rid_tmul, map_smul, smul_eq_mul, branchPoint_tmul]
    exact mul_comm _ _
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem liftRoot [IsAlgClosed K] [Module.Finite K C] [Finite W]
    (ht : ∀ q : C →ₐ[K] K, ∃ w, ∀ z, q z = p (ρ w z)) (n : ℕ) (hn : (n : K) ≠ 0)
    (q : FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of K) K))
    (χ : Multiplicative X →* Kˣ)
    (hχ : ∀ w, (∀ z, p (ρ w z) = p z) → ∀ x, χ (ofAdd (τ w x)) = χ (ofAdd x))
    (hr : ∀ x, (χ x : K) ^ n = branchPoint p K (q.val x)) :
    ∃ t : FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of K) K), t ^ n = q := by
  let r := Algebra.TensorProduct.rid K K C
  let Q := (Units.map r.toAlgHom.toMonoidHom).comp q.val
  have hQ (w x) : (Q (ofAdd (τ w x)) : C) = ρ w (Q (ofAdd x)) := by
    change r (q.val (ofAdd (τ w x))) = _
    rw [q.property]
    exact ridAct ρ w _
  obtain ⟨T, ⟨he, hT, _⟩, _⟩ := FixedWeil.equivariantRoots ρ τ p ht n hn Q χ hQ hχ
    (fun x => (hr x).trans (ridBranch p _).symm)
  let t := (Units.map r.symm.toAlgHom.toMonoidHom).comp T
  have ht' (x) : r (t x : C ⊗[K] K) = T x := r.apply_symm_apply _
  have hmem : t ∈ FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of K) K) := by
    intro w x
    apply Units.ext
    apply r.injective
    rw [ht', hT]
    exact (congrArg (ρ w) (ht' _).symm).trans (ridAct ρ w _).symm
  refine ⟨⟨t, hmem⟩, Subtype.ext ?_⟩
  apply MonoidHom.ext
  intro x
  apply Units.ext
  apply r.injective
  change r ((t x : C ⊗[K] K) ^ n) = _
  rw [map_pow, ht']
  exact congrArg Units.val (DFunLike.congr_fun he x)

open Polynomial in
private theorem torsionSpecializes [IsAlgClosed K] {A : Type u} [CommRing A] [Algebra K A]
    [IsDomain A] (f g : A →ₐ[K] K) (a : Aˣ) {n : ℕ} (hn : 0 < n) (h : a ^ n = 1) :
    Units.map f.toMonoidHom a = Units.map g.toMonoidHom a := by
  have hr : (a : A) ∈ (algebraMap K A).range := by
    apply (IsAlgClosed.splits _).mem_range_of_isRoot (X_pow_sub_C_ne_zero hn (1 : K))
    have ha : (a : A) ^ n = 1 := congrArg Units.val h
    simp [IsRoot, ha]
  obtain ⟨z, hz⟩ := hr
  apply Units.ext
  change f a = g a
  rw [← hz, f.commutes, g.commutes]

private theorem torsionValue {I : Type w} [Group I] {α : Representation ℤ I X}
    {A : Type u} [CommRing A] (q : fixedDualPoints α A) {x : X} {n : ℕ}
    (h : n • x ∈ Coinvariants.ker α) : q.val (ofAdd x) ^ n = 1 := by
  let χ := (coinvariantDualEquiv α A).symm q
  change χ (ofAdd (Coinvariants.mk α x)) ^ n = 1
  have hz : Coinvariants.mk α (n • x) = 0 := by rwa [Coinvariants.mk_eq_zero]
  rw [← map_pow, ← ofAdd_nsmul, ← map_nsmul, hz, ofAdd_zero, map_one]

/-- Neutrality supplies an invariant root at the branch. After lifting it, the
norm argument applies. Conversely torsion character values are constant on
every integral family. -/
theorem weilFibreComponents : WeilFibreComponentsStatement.{u,v,w} := by
  intro K C X _ _ _ _ _ _ _ _ W _ _ ρ τ p hn ht I _ π α hα hp k ev z
  constructor
  · intro h Λ _ φ hφ
    obtain ⟨χ, hχ⟩ := rootOfNeutral α _ h (Nat.card W) Nat.card_pos
    have hfix (w) (hw : ∀ a, p (ρ w a) = p a) (x) :
        χ.val (ofAdd (τ w x)) = χ.val (ofAdd x) := by
      obtain ⟨i, rfl⟩ := (hp w).mp hw
      rw [← hα]
      exact χ.property _ _
    have hr (x) : (χ.val x : K) ^ Nat.card W = branchPoint p K (z.val x) := by
      exact congrArg (fun t : fixedDualPoints α K => (t.val x : K)) hχ
    obtain ⟨y, rfl⟩ := liftRoot ρ τ p ht _ hn z χ.val hfix hr
    exact FixedWeil.normComponents ρ τ φ hφ y
  · intro h
    apply (fixedTorusComponents.2 α _).mpr
    rintro x ⟨n, hn, hx⟩
    let φ : FixedWeil.points ρ τ k →* Kˣ := {
      toFun y := (ev y).val (ofAdd x)
      map_one' := by rw [map_one]; rfl
      map_mul' a b := by rw [map_mul]; rfl }
    apply h φ
    intro A _ f g y
    let a := neronEvaluation ρ τ π.range p (fun w hw => (hp w).mpr hw) A y
    let q : fixedDualPoints α A := ⟨a.val, fun i m => by
      rw [hα]
      exact a.property _ ⟨i, rfl⟩ m⟩
    have he (r : A ⟶ k) : φ (FixedWeil.map ρ τ r y) =
        Units.map r.hom.toMonoidHom (q.val (ofAdd x)) :=
      neronEvaluation_naturality ρ τ π.range p (fun w hw => (hp w).mpr hw)
        (A := A) (A' := K) r.hom y _
    rw [he, he]
    exact torsionSpecializes (K := K) f.hom g.hom _ hn (torsionValue q hx)

end Langlands.Ngo.Local
