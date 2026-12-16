import Langlands.Endoscopy.Real.RealEllipticInvolutionStatement

/-! # The special orthogonal centralizer of a twisted sign -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticPlanes EllipticInvolution

namespace EllipticInvolution

/-- Commutation with the diagonal involution forces a product of automorphisms. -/
private theorem exists_prodCongr {U V : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [IsAddTorsionFree U] [IsAddTorsionFree V]
    (f : (U × V) ≃ₗ[ℂ] U × V)
    (h : ∀ u v, f (u, -v) = ((f (u, v)).1, -(f (u, v)).2)) :
    ∃ (a : U ≃ₗ[ℂ] U) (b : V ≃ₗ[ℂ] V), f = a.prodCongr b := by
  have h₁ (u : U) : (f (u, 0)).2 = 0 := by
    simpa [neg_eq_self] using (congrArg Prod.snd (h u 0)).symm
  have h₂ (v : V) : (f (0, v)).1 = 0 := by
    have e := h 0 v
    rw [show ((0 : U), -v) = -(0, v) by simp, map_neg] at e
    simpa [neg_eq_self] using congrArg Prod.fst e
  let a := LinearMap.fst ℂ U V ∘ₗ f.toLinearMap ∘ₗ LinearMap.inl ℂ U V
  let b := LinearMap.snd ℂ U V ∘ₗ f.toLinearMap ∘ₗ LinearMap.inr ℂ U V
  have hf : ⇑f = Prod.map a b := by
    funext ⟨u, v⟩
    change f (u, v) = ((f (u, 0)).1, (f (0, v)).2)
    calc
      _ = f (u, 0) + f (0, v) := by rw [← map_add]; simp
      _ = _ := by ext <;> simp [h₁, h₂]
  obtain ⟨ha, hb⟩ := Prod.map_bijective.mp (hf ▸ f.bijective : Function.Bijective (Prod.map a b))
  exact ⟨LinearEquiv.ofBijective a ha, LinearEquiv.ofBijective b hb,
    LinearEquiv.ext (congrFun hf)⟩

variable {m : ℕ} (r : PairSigns m)

/-- In diagonal coordinates the two form conditions are independent, while the
special condition is one equation on the pair of determinants. -/
private theorem mem_iff_of_action (f : Pairs m ≃ₗ[ℂ] Pairs m)
    (a : OddSpace (Pos r) ≃ₗ[ℂ] OddSpace (Pos r))
    (b : OddSpace (NegIdx r) ≃ₗ[ℂ] OddSpace (NegIdx r))
    (h : ∀ x, decompose r (f x) = (a (decompose r x).1, b (decompose r x).2)) :
    f ∈ centralizer r ↔ a ∈ plus r ∧ b ∈ minus r ∧
      LinearEquiv.det a * LinearEquiv.det b = 1 := by
  have hdet : LinearEquiv.det f = LinearEquiv.det a * LinearEquiv.det b := by
    have he : ((decompose r).symm.trans f).trans (decompose r) = a.prodCongr b := by
      apply LinearEquiv.ext
      intro x
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h,
        LinearEquiv.apply_symm_apply, LinearEquiv.prodCongr_apply]
    rw [← LinearEquiv.det_conj f (decompose r), he]
    apply Units.ext
    rw [Units.val_mul, LinearEquiv.coe_det, LinearEquiv.coe_det, LinearEquiv.coe_det]
    exact LinearMap.det_prodMap a.toLinearMap b.toLinearMap
  constructor
  · rintro ⟨⟨hf, hd⟩, _⟩
    refine ⟨?_, ?_, hdet.symm.trans hd⟩
    · intro x y
      have e := hf ((decompose r).symm (x, 0)) ((decompose r).symm (y, 0))
      simp only [split_cross r, h, LinearEquiv.apply_symm_apply, map_zero] at e
      exact add_right_cancel e
    · intro x y
      have e := hf ((decompose r).symm (0, x)) ((decompose r).symm (0, y))
      simp only [split_cross r, h, LinearEquiv.apply_symm_apply, map_zero] at e
      exact add_left_cancel e
  · rintro ⟨ha, hb, hd⟩
    refine ⟨⟨?_, hdet.trans hd⟩, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    · intro x y
      rw [split_cross r, split_cross r x y, h, h]
      exact congrArg₂ (· + ·) (ha _ _) (hb _ _)
    · apply LinearEquiv.ext
      intro x
      apply (decompose r).injective
      simp only [LinearEquiv.mul_apply, h, diagonal, map_neg]

/-- Restrict a centralizing isometry to the two axes in diagonal coordinates. -/
private theorem exists_blocks (t : centralizer r) :
    ∃ g : blocks r, ∀ x, decompose r (t.val x) =
      (g.val.1.val (decompose r x).1, g.val.2.val (decompose r x).2) := by
  let f := ((decompose r).symm.trans t.val).trans (decompose r)
  have comm (x : Pairs m) : t.val (twist r x) = twist r (t.val x) :=
    DFunLike.congr_fun (Subgroup.mem_centralizer_singleton_iff.mp t.property.2) x
  have hf (u : OddSpace (Pos r)) (v : OddSpace (NegIdx r)) :
      f (u, -v) = ((f (u, v)).1, -(f (u, v)).2) := by
    have h := diagonal r ((decompose r).symm (u, v))
    rw [LinearEquiv.apply_symm_apply] at h
    rw [← h]
    simp only [f, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, comm]
    exact diagonal r _
  obtain ⟨a, b, hab⟩ := exists_prodCongr f hf
  have action (x : Pairs m) :
      decompose r (t.val x) = (a (decompose r x).1, b (decompose r x).2) := by
    simpa only [f, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_apply] using DFunLike.congr_fun hab (decompose r x)
  obtain ⟨ha, hb, hd⟩ := (mem_iff_of_action r t.val a b action).mp t.property
  exact ⟨⟨(⟨a, ha⟩, ⟨b, hb⟩), hd⟩, action⟩

end EllipticInvolution

/-- Orthogonal sum identifies the determinant kernel with the centralizer of the twist. -/
theorem realEllipticInvolution : RealEllipticInvolutionStatement := by
  intro m r
  let F (g : blocks r) :=
    ((decompose r).trans (g.val.1.val.prodCongr g.val.2.val)).trans (decompose r).symm
  have act (g : blocks r) (x : Pairs m) : decompose r (F g x) =
      (g.val.1.val (decompose r x).1, g.val.2.val (decompose r x).2) := by
    simp only [F, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.prodCongr_apply]
  let φ (g : blocks r) : centralizer r := ⟨F g,
    (mem_iff_of_action r (F g) _ _ (act g)).mpr ⟨g.val.1.property, g.val.2.property, g.property⟩⟩
  have mul (g h : blocks r) : φ (g * h) = φ g * φ h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply (decompose r).injective
    change decompose r (F (g * h) x) = decompose r (F g (F h x))
    rw [act, act, act]
    rfl
  have inj : Function.Injective φ := by
    intro g h he
    have eq (z : OddSpace (Pos r) × OddSpace (NegIdx r)) :
        (g.val.1.val z.1, g.val.2.val z.2) = (h.val.1.val z.1, h.val.2.val z.2) := by
      have e : F g = F h := congrArg Subtype.val he
      have hz := congrArg (decompose r) (DFunLike.congr_fun e ((decompose r).symm z))
      rwa [act, act, LinearEquiv.apply_symm_apply] at hz
    exact Subtype.ext (Prod.ext
      (Subtype.ext (LinearEquiv.ext fun u => congrArg Prod.fst (eq (u, 0))))
      (Subtype.ext (LinearEquiv.ext fun v => congrArg Prod.snd (eq (0, v)))))
  have surj : Function.Surjective φ := by
    intro t
    obtain ⟨g, hg⟩ := exists_blocks r t
    exact ⟨g, Subtype.ext (LinearEquiv.ext fun x =>
      (decompose r).injective ((act g x).trans (hg x).symm))⟩
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' φ mul) ⟨inj, surj⟩, act⟩

end Langlands.Endoscopy.Real
