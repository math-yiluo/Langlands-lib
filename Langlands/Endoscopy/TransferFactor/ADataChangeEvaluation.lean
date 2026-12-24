import Langlands.Endoscopy.TransferFactor.ADataChangeCocycle
import Langlands.Endoscopy.Rigid.TorusLevelEvaluation
import Langlands.GroupScheme.Torus.WeilCocharacterTransfer
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence

/-! # Evaluation of the change cocycle on torus points -/

noncomputable section

open Classical CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.TorusPointsTensorGalois
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.TransferFactor.ADataChange

open TwistedConjugacy LocalDuality Rigid

universe u

variable {F K X : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X]
  {ρ : Representation ℤ (K ≃ₐ[F] K) X} {R : Finset X}
  {T S : CommGroupScheme (Spec (CommRingCat.of F))}

set_option backward.isDefEq.respectTransparency false in
theorem eval_eq (ν : Ylat F K T) (x : Kˣ) :
    WeilGm.cocharacterValue F K T (CommGroupScheme.groupHom ν) K x =
      cocharacterEval ν x := by
  have hbase : ((algSpec (CommRingCat.of K)).obj (Opposite.op (CommAlgCat.of K K))).hom =
      𝟙 (Spec (CommRingCat.of K)) := by
    rw [algSpec_obj_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  let unitLeft (f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K)) :
      Spec (CommRingCat.of K) ⟶ (Gm (Spec (CommRingCat.of K))).X.left :=
    ((Gm.affinePointsEquiv f).symm x).left
  have h := congrArg unitLeft hbase
  apply Over.OverMorphism.ext
  change (Lie.affineBaseChangeEquiv F K T.toGrp K
    ((Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm x ≫
      (CommGroupScheme.groupHom ν).hom.hom)).left = _
  rw [Lie.affineBaseChangeEquiv_left, Over.comp_left, Category.assoc, cocharacterEval_def,
    coefficientEvaluation_tmul_left]
  exact congrArg (fun p => p ≫ (CommGroupScheme.groupHom ν).hom.hom.left ≫
    Limits.pullback.fst T.X.hom (algebraBaseMap F K)) h

/-- Equivariant cocharacters and scalar arguments. Their parities are
opposite, so evaluation at opposite roots gives inverse points. -/
structure Family (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) where
  y : X → Ylat F K T
  b : X → Kˣ
  neg : ∀ x ∈ R, y (-x) = -y x
  even : ∀ x ∈ R, b (-x) = b x
  galois : ∀ σ, ∀ x ∈ R, y (ρ σ x) = torusAction F K T σ (y x)
  equiv : ∀ σ, ∀ x ∈ R, b (ρ σ x) = Units.map (σ : K →* K) (b x)

namespace Family

variable (D : Family ρ R T) (g : Gauge ρ R)
  (ho : IsOpen (ρ.asGroupHom.ker : Set (K ≃ₐ[F] K)))

def point (x : X) : affinePoints T.toGrp (CommAlgCat.of F K) := cocharacterEval (D.y x) (D.b x)

theorem point_neg (x : X) (hx : x ∈ R) : D.point (-x) = (D.point x)⁻¹ := by
  rw [point, D.neg x hx, D.even x hx, cocharacterEval_neg, point]

theorem point_galois (σ : K ≃ₐ[F] K) (x : X) (hx : x ∈ R) :
    D.point (ρ σ x) = σ • D.point x := by
  rw [point, D.galois σ x hx, D.equiv σ x hx, point, smul_cocharacterEval]

def z : Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)) :=
  g.cocycle D.point_neg D.point_galois

include ho in
theorem lc : IsLocallyConstant (D.z g).val := g.delta_lc ho D.point

def changeClass (ho : IsOpen (ρ.asGroupHom.ker : Set (K ≃ₐ[F] K))) : TorusH1 F K T :=
  lcClass (D.z g) (D.lc g ho)

include ho in
theorem class_eq_one_iff :
    D.changeClass g ho = 1 ↔ ∃ t : affinePoints T.toGrp (CommAlgCat.of F K),
      ∀ σ : K ≃ₐ[F] K, g.delta D.point σ = t / σ • t := by
  rw [Subtype.ext_iff]
  change Quotient.mk (cohomologySetoid _ _) (D.z g) = neutral _ _ ↔ _
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Quotient.exact h
    refine ⟨t, fun σ => ?_⟩
    have he : 1 = t⁻¹ * g.delta D.point σ * σ • t := ht σ
    rw [mul_assoc] at he
    exact eq_div_iff_mul_eq'.mpr (inv_mul_eq_one.mp he.symm).symm
  · rintro ⟨t, ht⟩
    refine Quotient.sound ⟨t, fun σ => ?_⟩
    change 1 = t⁻¹ * g.delta D.point σ * σ • t
    rw [ht, mul_assoc, div_mul_cancel, inv_mul_cancel]

include ho in
theorem class_eq_one_of_factor {d : X → Kˣ}
    (hd : ∀ σ, ∀ x ∈ R, d (ρ σ x) = Units.map (σ : K →* K) (d x))
    (hf : ∀ x ∈ R, D.b x = d x * d (-x)) : D.changeClass g ho = 1 := by
  let w (x : X) := cocharacterEval (D.y x) (d x)
  apply (D.class_eq_one_iff g ho).mpr
  refine ⟨∏ x ∈ R.filter g.pos, w x, g.delta_boundary (d := w) ?_ ?_⟩
  · intro σ x hx
    unfold w
    rw [smul_cocharacterEval, D.galois σ x hx, hd σ x hx]
  · intro x hx
    unfold w point
    rw [D.neg x hx, cocharacterEval_neg, div_inv_eq_mul, hf x hx, cocharacterEval_mul]

include ho in
theorem map_changeClass (E : Family ρ R S) (f : S ⟶ T)
    (hy : ∀ x ∈ R, E.y x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f = D.y x)
    (hb : E.b = D.b) :
    torusH1Map F K f (E.changeClass g ho) = D.changeClass g ho := by
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨1, fun σ => ?_⟩
  change g.delta D.point σ = (1 : affinePoints T.toGrp (CommAlgCat.of F K))⁻¹ *
    affinePointsTarget S.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)
      (g.delta E.point σ) * σ • 1
  rw [inv_one, one_mul, smul_one, mul_one, Gauge.delta, Gauge.delta, map_prod]
  refine Finset.prod_congr rfl fun x hx => ?_
  have hm := (Finset.mem_filter.mp hx).1
  split
  · rw [map_one]
  · rw [point, point, affinePointsTarget_cocharacterEval, latticeMap_apply, hy x hm, hb]

end Family

namespace Gauge

variable (hS : IsSplitTorus (baseChanged F K S).toGrp)
  (e : signed R ≃+ Ylat F K S)

private def form (x : X) : Ylat F K S →+ ℤ where
  toFun ν := (e.symm ν).val x
  map_zero' := by simp
  map_add' := by simp

private def liftedForm (x : X) : Ylat F K S →ₗ[ULift.{u} ℤ] ULift.{u} ℤ :=
  ((ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).symm.toLinearMap.comp
    (form e x).toIntLinearMap).restrictScalars (ULift.{u} ℤ)

/-- The `x`-coordinate of a point on the torus of the signed lattice,
computed by contracting the cocharacter factor. -/
def coord (x : X) : affinePoints S.toGrp (CommAlgCat.of F K) →* Kˣ :=
  ((TensorProduct.rid (ULift.{u} ℤ) (Additive Kˣ)).toLinearMap.comp
    ((TensorProduct.map LinearMap.id (liftedForm e x)).comp
      (coefficientPointEquiv F K S hS).symm.toLinearMap)).toAddMonoidHom.toMultiplicative

theorem coord_eval (x : X) (ν : Ylat F K S) (a : Kˣ) :
    coord hS e x (cocharacterEval ν a) = a ^ ((e.symm ν).val x) := by
  change ((TensorProduct.rid (ULift.{u} ℤ) (Additive Kˣ))
    (TensorProduct.map LinearMap.id (liftedForm e x)
      ((coefficientPointEquiv F K S hS).symm
        (coefficientPointEquiv F K S hS (Additive.ofMul a ⊗ₜ[ULift.{u} ℤ] ν))))).toMul = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul, TensorProduct.rid_tmul]
  exact congrArg Additive.toMul
    (Int.cast_smul_eq_zsmul (ULift.{u} ℤ) ((e.symm ν).val x) (Additive.ofMul a))

include hS in
private theorem point_induction {P : affinePoints S.toGrp (CommAlgCat.of F K) → Prop}
    (t : affinePoints S.toGrp (CommAlgCat.of F K))
    (h : ∀ ν : Ylat F K S, ∀ x : Kˣ, P (cocharacterEval ν x))
    (hm : ∀ t t', P t → P t' → P (t * t')) : P t := by
  obtain ⟨z, hz⟩ := (coefficientPointEquiv F K S hS).surjective (Additive.ofMul t)
  rw [← show (coefficientPointEquiv F K S hS z).toMul = t from congrArg Additive.toMul hz]
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul x ν => exact h ν x.toMul
  | add x y hx hy =>
    rw [map_add, toMul_add]
    exact hm _ _ hx hy

theorem coord_neg (x : X) (t : affinePoints S.toGrp (CommAlgCat.of F K)) :
    coord hS e (-x) t = (coord hS e x t)⁻¹ := by
  induction t using point_induction hS with
  | h ν a => rw [coord_eval, coord_eval, (e.symm ν).property.2, zpow_neg]
  | hm t t' ht ht' => rw [map_mul, map_mul, ht, ht', mul_inv]

theorem coord_smul (g : Gauge ρ R)
    (he : ∀ σ m, e (g.action σ m) = torusAction F K S σ (e m))
    (σ : K ≃ₐ[F] K) (x : X) (t : affinePoints S.toGrp (CommAlgCat.of F K)) :
    coord hS e x (σ • t) =
      Units.map (σ : K →* K) (coord hS e (ρ σ⁻¹ x) t) := by
  induction t using point_induction hS with
  | h ν a =>
    obtain ⟨m, rfl⟩ := e.surjective ν
    rw [smul_cocharacterEval, ← he, coord_eval, coord_eval, map_zpow,
      e.symm_apply_apply, e.symm_apply_apply]
    rfl
  | hm t t' ht ht' => rw [smul_mul', map_mul, map_mul, ht, ht', map_mul]

variable (g : Gauge ρ R) (D : Family ρ R S)
  (hy : ∀ x ∈ R, D.y x = e (g.vec x))

include hy in
theorem coord_delta {a : X} (ha : a ∈ R) (hp : g.pos a) (σ : K ≃ₐ[F] K) :
    coord hS e a (g.delta D.point σ) = if g.pos (ρ σ⁻¹ a) then 1 else D.b a := by
  rw [delta, map_prod, Finset.prod_eq_single_of_mem a (Finset.mem_filter.mpr ⟨ha, hp⟩)]
  · split
    · exact map_one _
    · rw [Family.point, hy a ha, coord_eval, e.symm_apply_apply, g.vec_apply ha]
      simp [(g.ne_neg ha).symm]
  · intro x hx hxa
    obtain ⟨hm, hpos⟩ := Finset.mem_filter.mp hx
    have hn : -a ≠ x := fun he => (g.flip a ha).mp (he.symm ▸ hpos) hp
    split
    · exact map_one _
    · rw [Family.point, hy x hm, coord_eval, e.symm_apply_apply, g.vec_apply hm]
      simp [hn, hxa.symm]

include hS hy in
theorem norm_of_trivial_pos
    (he : ∀ σ m, e (g.action σ m) = torusAction F K S σ (e m))
    (ho : IsOpen (ρ.asGroupHom.ker : Set (K ≃ₐ[F] K)))
    (hc : D.changeClass g ho = 1) {a : X} (ha : a ∈ R) (hp : g.pos a)
    (hs : IsSymmetric ρ a) : IsRootNorm ρ a (D.b a) := by
  obtain ⟨t, ht⟩ := (D.class_eq_one_iff g ho).mp hc
  have h (σ : K ≃ₐ[F] K) := g.coord_delta hS e D hy ha hp σ
  simp only [ht, map_div, g.coord_smul hS e he] at h
  obtain ⟨τ, hτ⟩ := hs
  refine ⟨coord hS e a t, ?_, τ, hτ, ?_⟩
  · intro σ hσ
    have hi : ρ σ⁻¹ a = a :=
      (congrArg (ρ σ⁻¹) hσ.symm).trans (Representation.inv_self_apply _ _ _)
    specialize h σ
    rw [hi, ite_eq_left hp, div_eq_one] at h
    exact congrArg Units.val h.symm
  · have hi : ρ τ⁻¹ a = -a := by
      have q := congrArg (ρ τ⁻¹) hτ
      rw [Representation.inv_self_apply, map_neg] at q
      exact neg_eq_iff_eq_neg.mp q.symm
    specialize h τ
    rw [hi, ite_eq_right (by simpa [g.flip a ha] using hp), coord_neg, map_inv,
      div_inv_eq_mul] at h
    exact congrArg Units.val h.symm

include hS hy in
theorem norm_of_trivial
    (he : ∀ σ m, e (g.action σ m) = torusAction F K S σ (e m))
    (ho : IsOpen (ρ.asGroupHom.ker : Set (K ≃ₐ[F] K)))
    (hc : D.changeClass g ho = 1) {a : X} (ha : a ∈ R)
    (hs : IsSymmetric ρ a) : IsRootNorm ρ a (D.b a) := by
  by_cases hp : g.pos a
  · exact g.norm_of_trivial_pos hS e D hy he ho hc ha hp hs
  have hs' : IsSymmetric ρ (-a) := by
    obtain ⟨σ, hσ⟩ := hs
    exact ⟨σ, by rw [map_neg, hσ]⟩
  have h := g.norm_of_trivial_pos hS e D hy he ho hc (g.roots.neg_mem a ha)
    ((g.flip a ha).mpr hp) hs'
  rw [D.even a ha] at h
  obtain ⟨y, hy', τ, hτ, hb⟩ := h
  rw [map_neg, neg_inj] at hτ
  exact ⟨y, fun σ hσ => hy' σ (by rw [map_neg, hσ]), τ, hτ, hb⟩

end Gauge

end Langlands.Endoscopy.TransferFactor.ADataChange
