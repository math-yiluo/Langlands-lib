import Langlands.Endoscopy.Cover.WeilTorus
import Langlands.Endoscopy.Cover.TorusProof

/-! # The unitary criterion and ordinary twists for genuine torus characters -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality Weil.Archimedean GroupTheory

universe u v w

section Pushout

variable {K P S : Type*} [CommGroup K] [Group P] [Group S]
  [TopologicalSpace K] [TopologicalSpace P] (D : GroupExtension K P S)
  (hD : D.inl.range ≤ Subgroup.center P) {n : ℕ} (x : K →ₜ* rootsOfUnity n ℂ)

omit [TopologicalSpace P] in
private theorem pushout_points (p : FinitePushout D hD x) :
    ∃ (a : rootsOfUnity n ℂ) (b : P), p = (finiteExtension D hD x).inl a *
      toFinitePushout D hD x b := by
  obtain ⟨⟨a,b⟩, rfl⟩ := QuotientGroup.mk'_surjective
    (centralPushoutRelation D hD (centreCharacter x)) p
  exact ⟨a, b, centralPushoutQuotient_pair D hD (centreCharacter x) a b⟩

private theorem unitary_iff_old [NeZero n] (θ : GenuineCharacter (finiteExtension D hD x).inl) :
    (∀ p, ‖(θ.val p : ℂ)‖ = 1) ↔ ∀ b, ‖(θ.val (toFinitePushout D hD x b) : ℂ)‖ = 1 := by
  refine ⟨fun h b => h _, fun h p => ?_⟩
  obtain ⟨a,b,rfl⟩ := pushout_points D hD x p
  rw [map_mul, θ.property, Units.val_mul, norm_mul, h, mul_one]
  exact Complex.norm_eq_one_of_mem_rootsOfUnity a.property

private theorem twist_old (θ ψ : GenuineCharacter (finiteExtension D hD x).inl)
    (χ : S →* ℂˣ) (h : ∀ b, ψ.val (toFinitePushout D hD x b) =
      θ.val (toFinitePushout D hD x b) * χ (D.rightHom b)) (p : FinitePushout D hD x) :
    ψ.val p = θ.val p * χ ((finiteExtension D hD x).rightHom p) := by
  obtain ⟨a,b,rfl⟩ := pushout_points D hD x p
  rw [map_mul, map_mul, map_mul, GroupExtension.rightHom_inl, one_mul,
    θ.property, ψ.property, h, mul_assoc]
  rfl

end Pushout

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {W : Type v} [Group W] [TopologicalSpace W]
  {ρ : Representation ℤ Γ M} {q : W →ₜ* Γ} {t : TwoCocycle ρ}
  {S : Type w} [CommGroup S] [TopologicalSpace S]
  {L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)} {hL : IsOrdinaryTorusLLC ρ q L}
  {hd : BoundedCochainLifting ρ q} {n : ℕ} {x : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ}

private theorem bounded_iff_quotient (c : ParameterCochain t q) (b : BoundedPairs ρ q)
    (z : ordinaryCocycles ρ q) (h : ∀ a, c.val a = (BoundedPairs.rep ρ q b).val.2 a * z.val a) :
    IsBoundedCochain c.val ↔ IsBoundedCochain z.val := by
  obtain ⟨B,hB,hb⟩ := (BoundedPairs.rep ρ q b).property.1
  constructor
  · rintro ⟨C,hC,hc⟩
    refine ⟨(fun p : AnalyticDual ρ × AnalyticDual ρ => p.1 / p.2) '' (C ×ˢ B),
      (hC.prod hB).image continuous_div', fun a =>
        ⟨(c.val a, (BoundedPairs.rep ρ q b).val.2 a), ⟨hc a,hb a⟩, ?_⟩⟩
    exact (congrArg (· / (BoundedPairs.rep ρ q b).val.2 a) (h a)).trans (mul_div_cancel_left _ _)
  · rintro ⟨C,hC,hc⟩
    exact ⟨(fun p : AnalyticDual ρ × AnalyticDual ρ => p.1 * p.2) '' (B ×ˢ C),
      (hB.prod hC).image continuous_mul, fun a =>
        ⟨((BoundedPairs.rep ρ q b).val.2 a, z.val a), ⟨hb a,hc a⟩, (h a).symm⟩⟩

/-- Compatibility of any character correspondence satisfying the evaluation formula
with the unitary criterion and twisting, for arbitrary base and Weil projection. -/
theorem unitaryAndTwist [NeZero n]
    (e : CochainClasses t q ≃ GenuineCharacter (torusExtension ρ q L hL hd x).inl)
    (he : let D := universalTorusExtension ρ q L hL hd
          let u := toFinitePushout D (universalTorusCentral ρ q L hL hd) x
          ∀ (c : ParameterCochain t q) (b : BoundedPairs ρ q), negativeDifferential ρ q b = t →
            ∃ z : ordinaryCocycles ρ q,
              (∀ w, c.val w = (BoundedPairs.rep ρ q b).val.2 w * z.val w) ∧
              ∀ p, (e (Quot.mk _ c)).val (u p) = Circle.toUnits (p.val.2 b) * L z (D.rightHom p)) :
    (∀ c : ParameterCochain t q,
      IsBoundedCochain c.val ↔ ∀ p, ‖((e (Quot.mk _ c)).val p : ℂ)‖ = 1) ∧
    (∀ (c : ParameterCochain t q) (z : ordinaryCocycles ρ q) p,
      (e (Quot.mk _ (twistCochain c z))).val p =
        (e (Quot.mk _ c)).val p * L z ((torusExtension ρ q L hL hd x).rightHom p)) := by
  obtain ⟨b,hb⟩ := hd t
  let D := universalTorusExtension ρ q L hL hd
  let hD := universalTorusCentral ρ q L hL hd
  constructor
  · intro c
    obtain ⟨z,hz,hθ⟩ := he c b hb
    rw [bounded_iff_quotient c b z hz, hL.2.2, unitary_iff_old D hD x]
    have hn (p : UniversalTorusCover ρ q L hL) :
        ‖((e (Quot.mk _ c)).val (toFinitePushout D hD x p) : ℂ)‖ = ‖(L z (D.rightHom p) : ℂ)‖ := by
      rw [hθ, Units.val_mul, norm_mul]
      change ‖(p.val.2 b : ℂ)‖ * _ = _
      rw [Circle.norm_coe, one_mul]
    constructor
    · exact fun h p => (hn p).trans (h _)
    · intro h s
      obtain ⟨p,rfl⟩ := D.rightHom_surjective s
      exact (hn p).symm.trans (h p)
  · intro c z
    obtain ⟨y,hy,hθ⟩ := he c b hb
    obtain ⟨r,hr,hψ⟩ := he (twistCochain c z) b hb
    have hr' : r = y * z := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro a
      apply mul_left_cancel (a := (BoundedPairs.rep ρ q b).val.2 a)
      change _ * r.val a = _ * (y.val a * z.val a)
      rw [← hr, ← mul_assoc, ← hy]
      rfl
    apply twist_old D hD x _ _ (L z).toMonoidHom
    intro p
    rw [hψ, hθ, hr', map_mul, ContinuousMonoidHom.mul_apply, mul_assoc]
    rfl

private theorem weilTorusAt (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F]
    [IsTopologicalGroup W] (π : W →ₜ* (K ≃ₐ[F] K)) : WeilTorusAt F K π := by
  intro T hT L hL hd
  have ha := (torusCover F K T hT).2 W π L hL hd
  refine ⟨ha, ?_⟩
  intro m _ y s hs
  obtain ⟨e,he,hp⟩ := ((ha.2.2.2.2 m y).2.2.2 s hs).2
  obtain ⟨hu,ht⟩ := unitaryAndTwist e he
  exact ⟨e, he, hu, ht, hp⟩

local instance : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩

/-- The local Weil versions, including unconditional complex cochain lifting. -/
theorem weilTorus : WeilTorusStatement.{u} := by
  refine ⟨?_, weilTorusAt ℝ ℂ RealWeil.toGalois, weilTorusAt ℂ ℂ (1 : ComplexWeil →ₜ* _), ?_⟩
  · intro k _ _ _ _ _ E _ _ _
    have : IsSepClosed E := IsSepClosure.sep_closed k
    have : Algebra.IsAlgebraic k E := IsSepClosure.separable.isAlgebraic
    exact weilTorusAt k E (Weil.Local.SepClosed.localProjection k E)
  · intro T s
    refine ⟨1, ?_⟩
    rw [map_one]
    symm
    apply (TwoCocycle.rep _).injective
    apply Subtype.ext
    funext ⟨a,b⟩
    rw [Subsingleton.elim a 1]
    exact (TwoCocycle.rep _ s).property.2.1 b

end Langlands.Endoscopy.Cover
