import Langlands.Endoscopy.Cover.RealTorus
import Langlands.Endoscopy.Cover.RealKernelProof
import Langlands.Endoscopy.Cover.RealPushoutProof

/-! # Comparison by the compact parts of projective characters -/

noncomputable section
namespace Langlands.Endoscopy.Cover

universe u v w r

/-- The projection `z ↦ z / |z|` of `ℂˣ` to the unit circle is continuous. -/
lemma continuous_circlePart : Continuous circlePart := by
  have h : Continuous (fun x : ℂˣ => (x : ℂ) / (‖(x : ℂ)‖ : ℂ)) :=
    Units.continuous_val.div (Complex.continuous_ofReal.comp Units.continuous_val.norm)
      (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.ne_zero))
  exact h.subtype_mk _

/-- A unit of norm one equals its unit-circle part. -/
lemma circlePart_unitary {x : ℂˣ} (hx : ‖(x : ℂ)‖ = 1) : Circle.toUnits (circlePart x) = x := by
  apply Units.ext
  change (x : ℂ) / (‖(x : ℂ)‖ : ℂ) = _
  rw [hx, Complex.ofReal_one, div_one]

namespace IsAdamsVoganFamily

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {c : RealConjugation Γ} {ρ : Representation ℤ Γ M}
  {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
  {T : Type w} [CommGroup T] [TopologicalSpace T]
  {L : ordinaryCocycles ρ q →* (T →ₜ* ℂˣ)}
  {A : Type r} [CommGroup A] [TopologicalSpace A]
  {D : GroupExtension (RealKernel ρ) A T}
  {P : ∀ t : TwoCocycle ρ, ParameterCochain t q → (A →ₜ* ℂˣ)}
  (h : IsAdamsVoganFamily c ρ q L D P)

include h in
private lemma ordinary_of_eq (t : TwoCocycle ρ) (a : ParameterCochain t q)
    (ht : t = 1) (z : ordinaryCocycles ρ q) (hz : ∀ w, a.val w = z.val w) (x : A) :
    P t a x = L z (D.rightHom x) := by
  subst t
  exact h.ordinary a z hz x

include h in
private lemma product_of_eq (t s r : TwoCocycle ρ) (a : ParameterCochain t q)
    (b : ParameterCochain s q) (e : ParameterCochain r q) (hr : r = t * s)
    (he : ∀ w, e.val w = a.val w * b.val w) (x : A) :
    P r e x = P t a x * P s b x := by
  subst r
  exact h.product _ _ a b e he x

/-- Projective characters evaluated on the group of bounded pairs. -/
def bounded (h : IsAdamsVoganFamily c ρ q L D P) : BoundedPairs ρ q →* (A →ₜ* ℂˣ) :=
  MonoidHom.mk' (fun b => P _ (boundedParameter ρ q b)) fun b d =>
    ContinuousMonoidHom.ext fun x => h.product_of_eq _ _ _ (boundedParameter ρ q b)
      (boundedParameter ρ q d) (boundedParameter ρ q (b * d)) (map_mul _ b d) (fun _ => rfl) x

/-- On ordinary bounded pairs the projective character is the ordinary character. -/
lemma bounded_kernel (k : (negativeDifferential ρ q).ker) (x : A) :
    h.bounded k.val x = L (kernelCocycle ρ q k) (D.rightHom x) :=
  h.ordinary_of_eq _ (boundedParameter ρ q k.val) k.property _ (fun _ => rfl) x

/-- A bounded pair over a cocycle of finite order has a unitary projective character. -/
lemma bounded_unitary (hL : IsOrdinaryTorusLLC ρ q L) (b : BoundedPairs ρ q)
    {n : ℕ} [NeZero n] (hn : negativeDifferential ρ q b ^ n = 1) (x : A) :
    ‖(h.bounded b x : ℂ)‖ = 1 := by
  let k : (negativeDifferential ρ q).ker := ⟨b ^ n, by rw [MonoidHom.mem_ker,map_pow,hn]⟩
  have hu := (hL.2.2 (kernelCocycle ρ q k)).mp
    (BoundedPairs.rep ρ q k.val).property.1 (D.rightHom x)
  rw [← h.bounded_kernel k x] at hu
  change ‖(h.bounded (b ^ n) x : ℂ)‖ = 1 at hu
  rw [map_pow, ContinuousMonoidHom.pow_apply, Units.val_pow_eq_pow_val, norm_pow] at hu
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne n)).mp (hu.trans (one_pow n).symm)

/-- The dual coordinate is evaluation followed by the compact projection. -/
def compactEvaluation (h : IsAdamsVoganFamily c ρ q L D P) : A →ₜ* PontryaginDual (BoundedPairs ρ q) where
  toFun x :=
    { toFun b := circlePart (h.bounded b x)
      map_one' := by simp
      map_mul' b d := by simp
      continuous_toFun := continuous_of_discreteTopology }
  map_one' := PontryaginDual.ext fun b => by change circlePart (h.bounded b 1) = 1; simp
  map_mul' x y := PontryaginDual.ext fun b => by
    change circlePart (h.bounded b (x * y)) = circlePart _ * circlePart _
    rw [map_mul, map_mul]
  continuous_toFun := by
    apply ContinuousMonoidHom.continuous_of_continuous_uncurry
    apply continuous_prod_of_discrete_right.mpr
    exact fun b => continuous_circlePart.comp (h.bounded b).continuous

/-- The point and the compact evaluation agree on ordinary bounded cocycles. -/
def comparison (hL : IsOrdinaryTorusLLC ρ q L)
    (hp : Continuous D.rightHom) : A →ₜ* UniversalTorusCover ρ q L hL where
  toFun x := ⟨(D.rightHom x, h.compactEvaluation x), by
    intro k
    change circlePart (h.bounded k.val x) = unitaryCorrespondence ρ q L hL k (D.rightHom x)
    rw [h.bounded_kernel]
    have he : Circle.toUnits (unitaryCorrespondence ρ q L hL k (D.rightHom x)) =
        L (kernelCocycle ρ q k) (D.rightHom x) := Units.ext rfl
    rw [← he, circlePart_toUnits]⟩
  map_one' := Subtype.ext (Prod.ext (map_one D.rightHom) (map_one h.compactEvaluation))
  map_mul' x y := Subtype.ext (Prod.ext (map_mul D.rightHom x y) (map_mul h.compactEvaluation x y))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact hp.prodMk h.compactEvaluation.continuous

variable (hL : IsOrdinaryTorusLLC ρ q L)

/-- On the real kernel the comparison is the real kernel embedding. -/
lemma comparison_inl (hd : BoundedCochainLifting ρ q) (hp : Continuous D.rightHom)
    (k : RealKernel ρ) : h.comparison hL hp (D.inl k) =
    (universalTorusExtension ρ q L hL hd).inl (realEmbedding c ρ k) := by
  refine Subtype.ext (Prod.ext (D.rightHom_inl k) (PontryaginDual.ext fun b => ?_))
  exact congrArg circlePart (h.type_eq _ (boundedParameter ρ q b) k)

include h in
private lemma projective_twist (t : TwoCocycle ρ) (a : ParameterCochain t q)
    (b : BoundedPairs ρ q) (hb : negativeDifferential ρ q b = t)
    (u : ordinaryCocycles ρ q) (hu : ∀ w, a.val w = (BoundedPairs.rep ρ q b).val.2 w * u.val w)
    (x : A) : P t a x = h.bounded b x * L u (D.rightHom x) := by
  let f : ParameterCochain (1 : TwoCocycle ρ) q := ⟨u.val, fun w v => by
    rw [u.property w v]
    exact (mul_one _).symm⟩
  rw [h.product_of_eq _ _ _ (boundedParameter ρ q b) f a (by rw [mul_one,hb]) hu x,
    h.ordinary f u (fun _ => rfl)]
  rfl

/-- The comparison pulls back the genuine character of each parameter to its projective
character. -/
lemma matching (hd : BoundedCochainLifting ρ q) (hp : Continuous D.rightHom)
    (ht : TorusCoverAt ρ q L hL hd) : RealTorusMatching ρ q L hL hd P (h.comparison hL hp) := by
  intro n _ χ t htχ u S
  obtain ⟨hn,e,he,hE⟩ := (ht.2.2.2.2 n χ).2.2.2 t htχ
  refine ⟨e,?_,hE⟩
  intro a x
  obtain ⟨b,hb⟩ := hd t
  obtain ⟨v,hv,hev⟩ := he a b hb
  have hn' : negativeDifferential ρ q b ^ n = 1 := by rw [hb,hn]
  exact (hev (h.comparison hL hp x)).trans <|
    (congrArg (fun y => y * L v (D.rightHom x))
      (circlePart_unitary (h.bounded_unitary hL b hn' x))).trans
      (h.projective_twist t a b hb v hv x).symm

end IsAdamsVoganFamily

/-- The compact projection on bounded pairs gives both the inclusion of
real covers and the correct character on every finite pushout. -/
theorem realTorus : RealTorusStatement.{u,v,w,r} := by
  intro Δ M _ _ _ _ d α V _ _ _ π S _ _ _ _ _ J hJ hl _ _ X _ _ _ _ H hc hH F hF
  let z := hF.comparison hJ hH.isOpenQuotientMap.continuous
  have ht := torusCoverAt α π J hJ hl (fun t => lGroupAt t π (IsLocallyConstant.of_discrete α))
  have hlc := ht.2.2.1
  have hR := ht.2.2.2.1
  refine ⟨z, ⟨?_, fun _ _ => rfl, hF.matching hJ hl _ ht⟩, ?_⟩
  · exact realPushout H hc (universalTorusExtension α π J hJ hl)
      (universalTorusCentral α π J hJ hl) hH hR (realKernelMap d α) z
      (realEmbedding_injective d α) (hF.comparison_inl hJ hl _) (fun _ => rfl)
  · rintro y ⟨hy,he,_⟩
    exact ContinuousMonoidHom.ext fun x => Subtype.ext
      (Prod.ext (hy.2.2.1 x) (PontryaginDual.ext (he x)))

end Langlands.Endoscopy.Cover
