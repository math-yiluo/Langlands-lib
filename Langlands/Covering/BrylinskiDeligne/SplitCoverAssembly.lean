import Langlands.GroupTheory.ExtensionPullback
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Assembling a split cover from root and torus factors -/

namespace Langlands.Covering.BrylinskiDeligne.SplitCoverAssembly

variable {A H E T G : Type*} [Group A] [Group H] [Group E] [Group T] [Group G]

/-- In the root factor, the preimage of the image of the torus. -/
abbrev Overlap (f : H →* G) (j : T →* G) : Subgroup H :=
  j.range.comap f

/-- A lifted torus action and a comparison homomorphism on the overlap. In
applications `H` is the group covering the simply connected derived points. -/
structure Data (f : H →* G) (j : T →* G) (S : GroupExtension A E T) where
  action : T →* MulAut H
  action_projects (t : T) (x : H) : f (action t x) = j t * f x * (j t)⁻¹
  comparison : Overlap f j →* E
  comparison_projects (x : Overlap f j) : j (S.rightHom (comparison x)) = f x
  comparison_equivariant (e : E) (x y : Overlap f j)
      (hy : (y : H) = action (S.rightHom e) x) :
    comparison y = e * comparison x * e⁻¹
  action_comparison (x : Overlap f j) :
    action (S.rightHom (comparison x)) = MulAut.conj (x : H)

namespace Data

variable {f : H →* G} {j : T →* G} {S : GroupExtension A E T} (d : Data f j S)

/-- The torus extension acts through its projection to the torus. -/
abbrev liftedAction : E →* MulAut H :=
  d.action.comp S.rightHom

private theorem action_mem_overlap (t : T) {x : H} (hx : x ∈ Overlap f j) :
    d.action t x ∈ Overlap f j := by
  obtain ⟨s, hs⟩ := hx
  exact ⟨t * s * t⁻¹, by rw [map_mul, map_mul, map_inv, hs, d.action_projects]⟩

/-- The antidiagonal copy of the overlap in the semidirect product. -/
def overlapHom : Overlap f j →* H ⋊[d.liftedAction] E where
  toFun x := ⟨(x : H)⁻¹, d.comparison x⟩
  map_one' := by
    apply SemidirectProduct.ext <;> simp
  map_mul' x y := by
    apply SemidirectProduct.ext
    · change ((x : H) * (y : H))⁻¹ =
        (x : H)⁻¹ * d.action (S.rightHom (d.comparison x)) (y : H)⁻¹
      rw [d.action_comparison, MulAut.conj_apply, ← mul_assoc, inv_mul_cancel_left,
        mul_inv_rev]
    · exact map_mul d.comparison x y

/-- Conjugation of the antidiagonal is given by the action of the torus factor. -/
instance overlapRange_normal : d.overlapHom.range.Normal where
  conj_mem z hz g := by
    obtain ⟨x, rfl⟩ := hz
    let y : Overlap f j := ⟨d.action (S.rightHom g.right) x,
      d.action_mem_overlap _ x.property⟩
    refine ⟨y, eq_mul_inv_iff_mul_eq.mpr ?_⟩
    apply SemidirectProduct.ext
    · change (y : H)⁻¹ * d.action (S.rightHom (d.comparison y)) g.left =
        g.left * d.action (S.rightHom g.right) (x : H)⁻¹
      rw [d.action_comparison, MulAut.conj_apply, ← mul_assoc, inv_mul_cancel_left]
      exact congrArg (g.left * ·) (map_inv (d.action (S.rightHom g.right)) (x : H)).symm
    · change d.comparison y * g.right = g.right * d.comparison x
      rw [d.comparison_equivariant g.right x y rfl, inv_mul_cancel_right]

/-- The quotient that identifies the two images of the overlap. -/
abbrev Cover := (H ⋊[d.liftedAction] E) ⧸ d.overlapHom.range

/-- The quotient map from the semidirect product. -/
def quotient : H ⋊[d.liftedAction] E →* d.Cover :=
  QuotientGroup.mk' _

/-- The map of the root factor to the quotient. -/
def rootFactor : H →* d.Cover :=
  d.quotient.comp SemidirectProduct.inl

/-- The map of the torus extension to the quotient. -/
def torusFactor : E →* d.Cover :=
  d.quotient.comp SemidirectProduct.inr

theorem quotient_pair (z : H ⋊[d.liftedAction] E) :
    d.quotient z = d.rootFactor z.left * d.torusFactor z.right := by
  change d.quotient z = d.quotient (SemidirectProduct.inl z.left) *
    d.quotient (SemidirectProduct.inr z.right)
  rw [← map_mul, SemidirectProduct.inl_left_mul_inr_right]

theorem factors_agree (x : Overlap f j) :
    d.rootFactor x = d.torusFactor (d.comparison x) := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨x⁻¹, ?_⟩
  apply SemidirectProduct.ext <;> simp [overlapHom, div_eq_mul_inv]

theorem torusFactor_injective : Function.Injective d.torusFactor := by
  apply (injective_iff_map_eq_one _).mpr
  intro e he
  have hr : (SemidirectProduct.inr e : H ⋊[d.liftedAction] E) ∈ d.overlapHom.range :=
    (QuotientGroup.eq_one_iff _).mp he
  obtain ⟨x, hx⟩ := hr
  have hx₁ : x = 1 := Subtype.ext (inv_eq_one.mp (congrArg SemidirectProduct.left hx))
  simpa [overlapHom, hx₁] using (congrArg SemidirectProduct.right hx).symm

section UniversalProperty

variable {L : Type*} [Group L]

/-- Compatible maps out of the two factors extend to the quotient. -/
def desc (u : H →* L) (v : E →* L)
    (action : ∀ e x, u (d.liftedAction e x) = v e * u x * (v e)⁻¹)
    (agree : ∀ x : Overlap f j, u x = v (d.comparison x)) : d.Cover →* L :=
  QuotientGroup.lift _ (SemidirectProduct.lift u v (fun e => MonoidHom.ext (action e))) (by
    rintro _ ⟨x, rfl⟩
    change u (x : H)⁻¹ * v (d.comparison x) = 1
    rw [map_inv, agree x, inv_mul_cancel])

@[simp] theorem desc_rootFactor (u : H →* L) (v : E →* L) (action) (agree) (x : H) :
    d.desc u v action agree (d.rootFactor x) = u x := by
  change u x * v 1 = u x
  simp

@[simp] theorem desc_torusFactor (u : H →* L) (v : E →* L) (action) (agree) (e : E) :
    d.desc u v action agree (d.torusFactor e) = v e := by
  change u 1 * v e = v e
  simp

/-- Maps out of the quotient are determined by their restrictions to the two factors. -/
theorem hom_ext {u v : d.Cover →* L}
    (hr : u.comp d.rootFactor = v.comp d.rootFactor)
    (ht : u.comp d.torusFactor = v.comp d.torusFactor) : u = v := by
  apply MonoidHom.ext
  intro z
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective d.overlapHom.range z
  change u (d.quotient w) = v (d.quotient w)
  simp only [d.quotient_pair, map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun hr w.left) (DFunLike.congr_fun ht w.right)

end UniversalProperty

/-- The projection induced by multiplication of the two images in `G`. -/
def projection : d.Cover →* G :=
  d.desc f (j.comp S.rightHom) (fun e x => d.action_projects (S.rightHom e) x)
    (fun x => (d.comparison_projects x).symm)

@[simp] theorem projection_quotient (z : H ⋊[d.liftedAction] E) :
    d.projection (d.quotient z) = f z.left * j (S.rightHom z.right) :=
  rfl

@[simp] theorem projection_rootFactor (x : H) :
    d.projection (d.rootFactor x) = f x := by
  simp [rootFactor]

@[simp] theorem projection_torusFactor (e : E) :
    d.projection (d.torusFactor e) = j (S.rightHom e) := by
  simp [torusFactor]

/-- The copy of the torus extension is the full preimage of the torus image. -/
theorem mem_torusFactor_range_iff (z : d.Cover) :
    z ∈ d.torusFactor.range ↔ d.projection z ∈ j.range := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨S.rightHom e, (d.projection_torusFactor e).symm⟩
  · intro hz
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective d.overlapHom.range z
    obtain ⟨t, ht⟩ := hz
    change j t = f v.left * j (S.rightHom v.right) at ht
    let x : Overlap f j := ⟨v.left, ⟨t * (S.rightHom v.right)⁻¹, by
      rw [map_mul, map_inv, ht, mul_inv_cancel_right]⟩⟩
    refine ⟨d.comparison x * v.right, ?_⟩
    rw [map_mul, ← d.factors_agree x]
    exact (d.quotient_pair v).symm

/-- Recover the given torus extension by pullback along an injective torus map. -/
noncomputable def torusPullbackEquiv (hj : Function.Injective j) :
    E ≃* Langlands.GroupTheory.Pullback d.projection j :=
  MulEquiv.ofBijective
    (Langlands.GroupTheory.pullbackLift d.projection j d.torusFactor S.rightHom
      (MonoidHom.ext d.projection_torusFactor)) (by
    constructor
    · intro e e' he
      exact d.torusFactor_injective (congrArg (fun z => z.1.1) he)
    · intro z
      have hz : z.1.1 ∈ d.torusFactor.range :=
        (d.mem_torusFactor_range_iff z.1.1).mpr ⟨z.1.2, z.property.symm⟩
      obtain ⟨e, he⟩ := hz
      refine ⟨e, Subtype.ext (Prod.ext he (hj ?_))⟩
      change j (S.rightHom e) = j z.1.2
      rw [← d.projection_torusFactor, he]
      exact z.property)

@[simp] theorem torusPullbackEquiv_fst (hj : Function.Injective j) (e : E) :
    Langlands.GroupTheory.pullbackFst d.projection j (d.torusPullbackEquiv hj e) =
      d.torusFactor e :=
  rfl

@[simp] theorem torusPullbackEquiv_snd (hj : Function.Injective j) (e : E) :
    Langlands.GroupTheory.pullbackSnd d.projection j (d.torusPullbackEquiv hj e) =
      S.rightHom e :=
  rfl

/-- If the root and torus images multiply onto `G`, the quotient is an
extension with precisely the kernel of the torus extension. -/
def extension (hj : Function.Injective j) (hG : ∀ g : G, ∃ x t, f x * j t = g) :
    GroupExtension A d.Cover G where
  inl := d.torusFactor.comp S.inl
  rightHom := d.projection
  inl_injective := d.torusFactor_injective.comp S.inl_injective
  range_inl_eq_ker_rightHom := by
    apply Subgroup.ext
    intro z
    rw [MonoidHom.mem_ker]
    constructor
    · rintro ⟨a, rfl⟩
      simp
    · intro hz
      have hz' : z ∈ d.torusFactor.range :=
        (d.mem_torusFactor_range_iff z).mpr ⟨1, (map_one j).trans hz.symm⟩
      obtain ⟨e, rfl⟩ := hz'
      have he : e ∈ S.inl.range := by
        rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
        apply hj
        simpa using hz
      obtain ⟨a, rfl⟩ := he
      exact ⟨a, rfl⟩
  rightHom_surjective := by
    intro g
    obtain ⟨x, t, ht⟩ := hG g
    obtain ⟨e, rfl⟩ := S.rightHom_surjective t
    exact ⟨d.quotient ⟨x, e⟩, ht⟩

/-- The assembled extension is central whenever the torus extension is central. -/
theorem extension_central (hj : Function.Injective j) (hG : ∀ g : G, ∃ x t, f x * j t = g)
    (hS : S.inl.range ≤ Subgroup.center E) :
    (d.extension hj hG).inl.range ≤ Subgroup.center d.Cover := by
  rintro _ ⟨a, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro z
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective d.overlapHom.range z
  change d.quotient v * d.quotient (SemidirectProduct.inr (S.inl a)) =
    d.quotient (SemidirectProduct.inr (S.inl a)) * d.quotient v
  rw [← map_mul, ← map_mul]
  apply congrArg d.quotient
  apply SemidirectProduct.ext
  · change v.left * d.liftedAction v.right 1 = 1 * d.liftedAction (S.inl a) v.left
    simp [liftedAction]
  · exact Subgroup.mem_center_iff.mp (hS ⟨a, rfl⟩) v.right

end Data
end Langlands.Covering.BrylinskiDeligne.SplitCoverAssembly
