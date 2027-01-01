import Langlands.Endoscopy.Cover.Levi.WeilTwist
import Langlands.Endoscopy.Cover.ChiParameterProof
import Langlands.Endoscopy.Cover.CoveredLGroupProof
import Langlands.Endoscopy.Cover.TitsSystemProof

/-! # Trivializing the Weil form of a central twist by χ-data -/

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality
open CoveredLGroup ChiParameterProof

universe u v w r s

namespace LeviWeilTwist

variable {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
  {ρ : Representation ℤ Γ M} {υ : Representation ℤ Γ N}
  {W : Type w} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
  {B : Type r} {E : Type s} [Group B] [Group E] [TopologicalSpace B] [TopologicalSpace E]
  {S : GroupExtension B E W} (A : DualExtension υ q S)
  (f : Representation.IntertwiningMap υ ρ)

/-- A cocycle transition on the torus induces one on the central twists. -/
theorem pullTransition [IsTopologicalGroup W] [IsTopologicalGroup E]
    {t t' : TwoCocycle ρ} (a : C(W, AnalyticDual ρ)) (ha : IsTransition q t t' a) :
    ∃ e : CoveredLGroup A (adjointCocycle f t) ≃ₜ* CoveredLGroup A (adjointCocycle f t'),
      (∀ y, (e y).val = S.inl (A.center (analyticPull f (a (S.rightHom y.val)))) * y.val) ∧
      (∀ b, e (inl A _ b) = inl A _ b) ∧
      ∀ y, projection A _ (e y) = projection A _ y := by
  let d : C(W, AnalyticDual υ) := ⟨fun w => analyticPull f (a w),
    (analyticPull f).continuous.comp a.continuous⟩
  have hd : IsTransition q (adjointCocycle f t) (adjointCocycle f t') d := by
    intro w v
    have h := congrArg (analyticPull f) (ha w v)
    simp only [map_mul, analyticPull_smul] at h
    exact h
  exact ((law A _).2.2.2.2.2 _ d hd).exists

/-- A parameter cochain identifies the ordinary extension with the twist
by the image of its label. -/
theorem ofParameter [IsTopologicalGroup W] [IsTopologicalGroup E]
    {t : TwoCocycle ρ} (a : ParameterCochain t q) :
    ∃ e : E ≃ₜ* CoveredLGroup A (adjointCocycle f t),
      (∀ x, (e x).val = S.inl (A.center (analyticPull f (a.val (S.rightHom x)))) * x) ∧
      (∀ b, e (S.inl b) = inl A _ b) ∧
      ∀ x, projection A _ (e x) = S.rightHom x := by
  have ha : IsTransition q 1 t a.val := by
    intro w v
    rw [show factor q (1 : TwoCocycle ρ) w v = 1 from rfl, mul_one, a.property, mul_comm]
  obtain ⟨e, he, hi, hp⟩ := pullTransition A f a.val ha
  let e₀ : E ≃ₜ* CoveredLGroup A (adjointCocycle f 1) :=
    { (forget A _).symm with
      map_mul' := by
        intro x y
        apply CoveredLGroup.ext
        change x * y = κ A 1 * (x * y)
        rw [map_one, one_mul] }
  exact ⟨e₀.trans e, fun x => he (e₀ x), hi, fun x => hp (e₀ x)⟩

private theorem val_inl_mul {t : TwoCocycle υ} (b : B) (y : CoveredLGroup A t) :
    (inl A t b * y).val = S.inl b * y.val := by
  rw [val_mul]
  change κ A (factor q t (S.rightHom (S.inl b)) _) * _ = _
  rw [S.rightHom_inl, factor_one, map_one, one_mul]
  rfl

private theorem val_mul_inl {t : TwoCocycle υ} (y : CoveredLGroup A t) (b : B) :
    (y * inl A t b).val = y.val * S.inl b := by
  rw [val_mul]
  change κ A (factor q t _ (S.rightHom (S.inl b))) * _ = _
  rw [S.rightHom_inl, one_factor, map_one, one_mul]
  rfl

/-- Conjugation in a twisted extension changes the multiplier by a coboundary. -/
private theorem val_conjugate {t : TwoCocycle υ} (x : E) (y : CoveredLGroup A t)
    (a z : AnalyticDual ρ) (hy : y.val = S.inl (A.center.comp (analyticPull f) a) * x) :
    let c := A.center.comp (analyticPull f)
    let b := inl A t (c z)
    (b * y * b⁻¹).val = S.inl (c (z * a * (q (S.rightHom x) • z⁻¹))) * x := by
  intro c b
  have act (d : AnalyticDual ρ) : x * S.inl (c d) = S.inl (c (q (S.rightHom x) • d)) * x := by
    change x * S.inl (A.center (analyticPull f d)) = S.inl (A.center (analyticPull f _)) * x
    rw [analyticPull_smul, A.action]
  change y.val = S.inl (c a) * x at hy
  dsimp only [b]
  rw [← map_inv, val_mul_inl, val_inl_mul, hy, ← map_inv c, mul_assoc, mul_assoc, act]
  simp only [map_mul, mul_assoc]

end LeviWeilTwist

open LeviWeilTwist

/-- The χ-data isomorphism of Weil forms, with its gauge transition,
conjugacy for changes of representatives and variation by ζ-data. -/
theorem leviWeilTwist : LeviWeilTwistStatement.{u,v,w,r,s} := by
  intro F K _ _ _ _ _ _ T R _ D P W _ _ _ q hq art hArt B E _ _ _ _ _ _ S N _ υ A f u c Ch
  have ht (p : D.Gauge) (H : D.WeilChoice q) (χ : Ch) :
      ∃ e : E ≃ₜ* CoveredLGroup A (u p),
        (∀ x, (e x).val = S.inl (c (H.chiParameter art p χ.val (S.rightHom x))) * x) ∧
        (∀ b, e (S.inl b) = inl A (u p) b) ∧
        ∀ x, projection A (u p) (e x) = S.rightHom x :=
    ofParameter A f (t := P.cocycle p)
      ⟨⟨_, continuous_chiParameter hArt H p χ.property.2⟩,
        chiParameter_mul hArt χ.property.1 P p H⟩
  choose twist hval hinl hproj using ht
  refine ⟨nonempty_weilChoice D q hq, twist, ?_, ?_, ?_⟩
  · intro p H χ r
    refine ⟨?_, hval p H χ, hinl p H χ, hproj p H χ⟩
    intro w v
    have hi : (lCocycle (P.cocycle p) (q w, q v))⁻¹ = lCocycle (P.cocycle p) (q w, q v) := by
      rw [P.lCocycle_eq, D.analyticTits_eq, D.signProduct_inv]
    rw [← mul_inv_eq_iff_eq_mul, hi]
    exact (chiParameter_mul hArt χ.property.1 P p H w v).symm
  · intro p p'
    let a : C(W, AnalyticDual (torusAction F K T)) := ⟨fun w => D.gaugeChange p p' (q w),
      (continuous_of_discreteTopology (f := D.gaugeChange p p')).comp q.continuous⟩
    have ha : IsTransition q (P.cocycle p) (P.cocycle p') a := by
      intro w v
      dsimp only [a, ContinuousMap.coe_mk, factor]
      rw [map_mul, mul_comm, P.differential, mul_comm]
    obtain ⟨e, he, _, _⟩ := pullTransition A f a ha
    have he' (y : CoveredLGroup A (u p)) :
        (e y).val = S.inl (c (D.gaugeChange p p' (q (S.rightHom y.val)))) * y.val := he y
    refine ⟨e, he', ?_⟩
    intro H H' χ
    obtain ⟨z, hz⟩ := chiParameter_change hArt χ.property.1 p p' H H'
    refine ⟨z, ?_⟩
    intro b x
    have hy : (e (twist p H χ x)).val = S.inl (c (H.chiParameter art p χ.val (S.rightHom x) *
        D.gaugeChange p p' (q (S.rightHom x)))) * x := by
      rw [he', hval, map_mul S.rightHom, S.rightHom_inl, one_mul,
        mul_comm (H.chiParameter _ _ _ _), map_mul c, map_mul S.inl, mul_assoc]
    apply CoveredLGroup.ext
    rw [hval, hz]
    exact (val_conjugate A f x _ _ z hy).symm
  · intro p H χ χ' ζ _ _ hχ x
    apply CoveredLGroup.ext
    rw [val_inl_mul, hval, hval, hχ, chiParameter_mul_data,
      mul_comm (H.chiParameter _ _ _ _), map_mul c, map_mul S.inl, mul_assoc]

end Langlands.Endoscopy.Cover
