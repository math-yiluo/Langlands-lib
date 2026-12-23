import Langlands.Endoscopy.Cover.RealEGroup
import Langlands.Endoscopy.Cover.RealPushout

/-! # The real torus comparison and matching of projective characters -/

noncomputable section
namespace Langlands.Endoscopy.Cover

universe u v w r

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  (c : RealConjugation Γ) (ρ : Representation ℤ Γ M)
  {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ)
  {T : Type w} [CommGroup T] [TopologicalSpace T]
  (L : ordinaryCocycles ρ q →* (T →ₜ* ℂˣ))
  {A : Type r} [CommGroup A] [TopologicalSpace A]
  (D : GroupExtension (RealKernel ρ) A T)

/-- The E-group parameter on a bounded pair. -/
def boundedParameter (b : BoundedPairs ρ q) : ParameterCochain (negativeDifferential ρ q b) q :=
  ⟨(BoundedPairs.rep ρ q b).val.2, (BoundedPairs.rep ρ q b).property.2⟩

/-- The input from the projective torus correspondence in Adams–Vogan §5,
written on representatives with multiplicative and ordinary normalizations. -/
structure IsAdamsVoganFamily
    (P : ∀ t : TwoCocycle ρ, ParameterCochain t q → (A →ₜ* ℂˣ)) : Prop where
  type_eq : ∀ t a k, P t a (D.inl k) = realValue c ρ t k
  ordinary : ∀ (a : ParameterCochain (1 : TwoCocycle ρ) q) (z : ordinaryCocycles ρ q),
    (∀ w, a.val w = z.val w) → ∀ x, P 1 a x = L z (D.rightHom x)
  product : ∀ t s (a : ParameterCochain t q) (b : ParameterCochain s q)
    (e : ParameterCochain (t * s) q), (∀ w, e.val w = a.val w * b.val w) →
      ∀ x, P (t * s) e x = P t a x * P s b x

/-- The map of kernels with discrete source. -/
def realKernelMap [TopologicalSpace (RealKernel ρ)] [DiscreteTopology (RealKernel ρ)] :
    RealKernel ρ →ₜ* PontryaginDual (TwoCocycle ρ) :=
  ⟨realEmbedding c ρ, continuous_of_discreteTopology⟩

variable (hL : IsOrdinaryTorusLLC ρ q L) (hd : BoundedCochainLifting ρ q)
  (P : ∀ t : TwoCocycle ρ, ParameterCochain t q → (A →ₜ* ℂˣ))

/-- On the finite pushout the genuine character labeled by a parameter pulls
back on the real extension to the projective character with that label. -/
def RealTorusMatching (z : A →ₜ* UniversalTorusCover ρ q L hL) : Prop :=
  let R := universalTorusExtension ρ q L hL hd
  ∀ (n : ℕ) [NeZero n] (χ : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ)
    (t : TwoCocycle ρ), Represents ρ χ t →
    let u := toFinitePushout R (universalTorusCentral ρ q L hL hd) χ
    let S := torusExtension ρ q L hL hd χ
    ∃ e : CochainClasses t q ≃ GenuineCharacter S.inl,
      (∀ (a : ParameterCochain t q) x, (e (Quot.mk _ a)).val (u (z x)) = P t a x) ∧
      ∃ E : GenuineCharacter S.inl ≃ ParameterClasses t q,
        ∀ a : ParameterCochain t q, ∃ φ : ParameterLift t q,
          (∀ w, (φ.val w).left = a.val w) ∧ E (e (Quot.mk _ a)) = Quot.mk _ φ

/-- Kaletha, Proposition 2.9.3 and Corollary 2.9.4, with the ordinary torus
and projective torus inputs stated on parameter representatives. -/
def RealTorusStatement : Prop :=
  ∀ {Δ M' : Type u} [Group Δ] [TopologicalSpace Δ] [DiscreteTopology Δ] [AddCommGroup M']
    (d : RealConjugation Δ) (α : Representation ℤ Δ M')
    {V : Type v} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] (π : V →ₜ* Δ)
    {S : Type w} [CommGroup S] [TopologicalSpace S] [IsTopologicalGroup S]
    [T2Space S] [LocallyCompactSpace S] (J : ordinaryCocycles α π →* (S →ₜ* ℂˣ))
    (hJ : IsOrdinaryTorusLLC α π J) (hl : BoundedCochainLifting α π)
    [TopologicalSpace (RealKernel α)] [DiscreteTopology (RealKernel α)]
    {X : Type r} [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
    (H : GroupExtension (RealKernel α) X S) (hc : H.inl.range ≤ Subgroup.center X)
    (_ : TopologicalGroup.IsSES H.inl H.rightHom)
    (F : ∀ t : TwoCocycle α, ParameterCochain t π → (X →ₜ* ℂˣ)),
    IsAdamsVoganFamily d α π J H F →
    ∃! z : X →ₜ* UniversalTorusCover α π J hJ,
      RealComparison H hc (universalTorusExtension α π J hJ hl)
        (universalTorusCentral α π J hJ hl) (realKernelMap d α) z ∧
      (∀ x b, (z x).val.2 b = circlePart (F _ (boundedParameter α π b) x)) ∧
      RealTorusMatching α π J hJ hl F z

end Langlands.Endoscopy.Cover
