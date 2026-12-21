import Langlands.Ngo.Counting.AffineTwist
import Langlands.Ngo.Counting.TwistedPoints
import Langlands.AnthropicFLT.P2M.Sol.S_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.Connected

/-! # Realizing a finite order endomorphism by geometric Frobenius -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry ProEtale CondensedRing

namespace Langlands.Ngo.Counting

universe u

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))

/-- A positive power of geometric Frobenius acts as `f` at some geometric point over `k`. -/
def RealizesFrobenius (f : X ⟶ X) : Prop :=
  ∃ (n : ℕ) (y : Spec (.of (AlgebraicClosure k)) ⟶ X),
    y ≫ p = specAlgebraicClosure k ∧
    (specGeometricFrobenius k ^ (n + 1)).asIso.hom ≫ y = y ≫ f

theorem realizesFrobenius_affine [IsAffine X] [IsIntegral X] [LocallyOfFiniteType p]
    (f : X ⟶ X) (hf : f ≫ p = p) {d : ℕ} (hd : 0 < d) (h : End.of f ^ d = 1) :
    RealizesFrobenius p f := by
  let := Fintype.ofFinite k
  let i : CommRingCat.of k ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso _).inv ≫ p.appTop
  have hi : Spec.map i = X.isoSpec.inv ≫ p := by
    unfold i
    rw [Spec.map_comp, ← Scheme.isoSpec_inv_naturality]
    congr 1
    rw [← cancel_mono (Spec (.of k)).toSpecΓ]
    simp
  let : Algebra k Γ(X, ⊤) := i.hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, ⊤) := by
    change i.hom.FiniteType
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hi]
    infer_instance
  have : IsIso f := (isUnit_iff_isIso (End.of f)).mp (.of_pow_eq_one h hd.ne')
  have : IsIso f.appTop := by
    refine ⟨(inv f).appTop, ?_, ?_⟩ <;> rw [← Scheme.Hom.comp_appTop] <;> simp
  let r : Γ(X, ⊤) ≃ₐ[k] Γ(X, ⊤) :=
    { (asIso f.appTop).commRingCatIsoToRingEquiv with
      commutes' := fun a => by
        change f.appTop (p.appTop ((Scheme.ΓSpecIso _).inv a)) = _
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hf]
        rfl }
  have hr (n : ℕ) (a : Γ(X, ⊤)) : (r ^ n) a = (End.of f ^ n).asHom.appTop a := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, pow_succ, End.mul_asHom, Scheme.Hom.comp_appTop]
      rfl
  have hrd : r ^ d = 1 := by
    ext a
    rw [hr, h]
    rfl
  obtain ⟨l, hl, x, hx⟩ := exists_geometric_twist r hd hrd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  let g : Γ(X, ⊤) ⟶ CommRingCat.of (AlgebraicClosure k) := CommRingCat.ofHom x.toRingHom
  refine ⟨n, Spec.map g ≫ X.isoSpec.inv, ?_, ?_⟩
  · rw [Category.assoc, ← hi, ← Spec.map_comp, specAlgebraicClosure]
    congr 1
    ext a
    exact x.commutes a
  · rw [specGeometricFrobenius_pow_hom_eq_geometricFrobeniusField_pow_hom, Iso.pow_hom_eq_pow,
      geometricFrobeniusField_hom_pow, Category.assoc, ← Scheme.isoSpec_inv_naturality,
      ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    ext a
    exact hx a

/-- An affine morphism preserved by `f` supplies an invariant affine open. -/
theorem realizesFrobenius_of_affineHom [IsIntegral X] [LocallyOfFiniteType p]
    {S : Scheme.{u}} (π : X ⟶ S) [IsAffineHom π]
    (f : X ⟶ X) (hf : f ≫ p = p) (hπ : f ≫ π = π)
    {d : ℕ} (hd : 0 < d) (h : End.of f ^ d = 1) : RealizesFrobenius p f := by
  let x : X := Classical.arbitrary X
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show π x ∈ (⊤ : S.Opens) from trivial)
  let V := π ⁻¹ᵁ U
  have : Nonempty V.toScheme := ⟨⟨x, hx⟩⟩
  have : IsAffine V.toScheme := hU.preimage π
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have hV : V ≤ f ⁻¹ᵁ V := by
    unfold V
    rw [← Scheme.Hom.comp_preimage, hπ]
  let g := f.resLE V V hV
  have hg : g ≫ V.ι = V.ι ≫ f := Scheme.Hom.resLE_comp_ι f hV
  have hg' : g ≫ V.ι ≫ p = V.ι ≫ p := by rw [← Category.assoc, hg, Category.assoc, hf]
  have hgpow (n : ℕ) : (End.of g ^ n).asHom ≫ V.ι = V.ι ≫ (End.of f ^ n).asHom := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, End.mul_asHom, End.mul_asHom, Category.assoc, ih,
        ← Category.assoc, hg, Category.assoc]
  have hgd : End.of g ^ d = 1 := by
    apply End.ext
    rw [← cancel_mono V.ι, hgpow, h]
    simp
  obtain ⟨n, y, hy, he⟩ := realizesFrobenius_affine (V.ι ≫ p) g hg' hd hgd
  refine ⟨n, y ≫ V.ι, (Category.assoc _ _ _).trans hy, ?_⟩
  rw [← Category.assoc, he, Category.assoc, hg, Category.assoc]

variable (P : X.FiniteEtale)

/-- The action of deck transformations on the underlying scheme. -/
def deckEnd : Aut P →* End P.obj.left where
  toFun r := End.of r.asIso.hom.hom.left
  map_one' := rfl
  map_mul' _ _ := rfl

theorem hasTwistedPoint_of_integral [LocallyOfFiniteType p] [IsIntegral P.obj.left]
    [Finite (Aut P)] (r : Aut P) : HasTwistedPoint p P r := by
  have hπ : r.asIso.hom.hom.left ≫ P.obj.hom = P.obj.hom := Over.w _
  have hpow : deckEnd P r ^ orderOf r = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  exact realizesFrobenius_of_affineHom (X := P.obj.left) (P.obj.hom ≫ p) P.obj.hom r.asIso.hom.hom.left
    (by rw [← Category.assoc, hπ]) hπ (orderOf_pos r) hpow

open PreGaloisCategory Scheme.FiniteEtale
open P2MW.S_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral.S17A0

/-- Every deck transformation of a connected finite étale cover of a smooth
connected scheme over a finite field occurs at a twisted point. -/
theorem hasTwistedPoint_of_smooth [Smooth p] [ConnectedSpace X] [IsConnected P]
    (r : Aut P) : HasTwistedPoint p P r := by
  have : ConnectedSpace P.obj.left := connectedSpace_of_isConnected P
  have : IsIntegral P.obj.left := isIntegral_of_smooth_of_connectedSpace
    (X := P.obj.left) (P.obj.hom ≫ p)
  exact hasTwistedPoint_of_integral p P r

end Langlands.Ngo.Counting
