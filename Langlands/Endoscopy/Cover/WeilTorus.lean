import Langlands.Endoscopy.Cover.Torus
import Langlands.Weil.Archimedean
import Langlands.Weil.Local.Assembly
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Unitarity and twists in the torus correspondence over local Weil groups -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality Weil.Archimedean

universe u v

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {W : Type v} [Group W] [TopologicalSpace W]
  {ρ : Representation ℤ Γ M} {q : W →ₜ* Γ} {t : TwoCocycle ρ}

/-- Multiplication by a continuous one-cocycle preserves the differential. -/
def twistCochain (c : ParameterCochain t q) (z : ordinaryCocycles ρ q) : ParameterCochain t q :=
  ⟨c.val * z.val, by
    intro w v
    simp only [ContinuousMap.mul_apply, c.property, z.property w v, smul_mul']
    ac_rfl⟩

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  [TopologicalSpace F]
  (π : W →ₜ* (K ≃ₐ[F] K))

/-- The cover correspondence for the indicated projection with the boundedness
criterion and equivariance under twisting by ordinary torus characters. -/
def WeilTorusAt : Prop :=
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsTorus T.toGrp)
    (L : ordinaryCocycles (torusAction F K T) π →* (TorusPoints F T →ₜ* ℂˣ))
    (hL : IsOrdinaryTorusLLC (torusAction F K T) π L)
    (hd : BoundedCochainLifting (torusAction F K T) π),
    let a := torusAction F K T
    TorusCoverAt a π L hL hd ∧
    ∀ (n : ℕ) [NeZero n] (x : PontryaginDual (TwoCocycle a) →ₜ* rootsOfUnity n ℂ)
      (s : TwoCocycle a), Represents a x s →
      let D := universalTorusExtension a π L hL hd
      let u := toFinitePushout D (universalTorusCentral a π L hL hd) x
      let R := torusExtension a π L hL hd x
      ∃ e : CochainClasses s π ≃ GenuineCharacter R.inl,
        (∀ (c : ParameterCochain s π) (b : BoundedPairs a π), negativeDifferential a π b = s →
          ∃ z : ordinaryCocycles a π,
            (∀ w, c.val w = (BoundedPairs.rep a π b).val.2 w * z.val w) ∧
            ∀ p, (e (Quot.mk _ c)).val (u p) = Circle.toUnits (p.val.2 b) * L z (D.rightHom p)) ∧
        (∀ c : ParameterCochain s π,
          IsBoundedCochain c.val ↔ ∀ p, ‖((e (Quot.mk _ c)).val p : ℂ)‖ = 1) ∧
        (∀ (c : ParameterCochain s π) (z : ordinaryCocycles a π) p,
          (e (Quot.mk _ (twistCochain c z))).val p =
            (e (Quot.mk _ c)).val p * L z (R.rightHom p)) ∧
        ∃ E : GenuineCharacter R.inl ≃ ParameterClasses s π,
          ∀ c : ParameterCochain s π, ∃ φ : ParameterLift s π,
            (∀ w, (φ.val w).left = c.val w) ∧ E (e (Quot.mk _ c)) = Quot.mk _ φ

local instance : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩

/-- Local Weil versions of Corollary 2.2.4(3)–(4) with twist and unitarity
compatibility, as used in the proof of Proposition 2.9.3. -/
def WeilTorusStatement : Prop :=
  (∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k]
    (E : Type u) [Field E] [Algebra k E] [IsSepClosure k E],
    letI : IsSepClosed E := IsSepClosure.sep_closed k
    letI : Algebra.IsAlgebraic k E := IsSepClosure.separable.isAlgebraic
    WeilTorusAt k E (Weil.Local.SepClosed.localProjection k E)) ∧
  WeilTorusAt ℝ ℂ RealWeil.toGalois ∧
  WeilTorusAt ℂ ℂ (1 : ComplexWeil →ₜ* (ℂ ≃ₐ[ℂ] ℂ)) ∧
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of ℂ))),
    BoundedCochainLifting (torusAction ℂ ℂ T) (1 : ComplexWeil →ₜ* (ℂ ≃ₐ[ℂ] ℂ))


end Langlands.Endoscopy.Cover
