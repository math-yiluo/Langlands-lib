import Langlands.Shimura.Unitary.DivisionStrongMultiplicityOneStatement
import Langlands.Shimura.Unitary.CanonicalL2Automorphism
import Langlands.Shimura.Unitary.DivisionAdelicInvolutionRational
import Langlands.Shimura.Unitary.DivisionLocalInvolutionTransfer

/-! # Clozel's involution stability from strong multiplicity one

Clozel 1991, Corollary 3.4, for the Harris division transfer, reduced to strong multiplicity one
for the division group (`DivisionStrongMultiplicityOneStatement`).

Let `θ` be Clozel's involution of `G(𝔸_E)` and `T` a closed irreducible summand of `L²([G])`
whose local constituents at almost all finite places match, in matrix charts, the local
components of a conjugate self-dual cuspidal representation `π`. Pullback along `θ` is a
unitary operator `U` of `L²([G])` with `T ∘ θ ≅ U(T)` isometrically, and `U(T)` is again a
closed irreducible summand. At a finite place `q = c(p)` with `p` and `q` outside the
exceptional set, `θ` carries the copy of `G(E_q)` to the copy of `G(E_p)` by the local component
`θ_p`, so `τ_p ∘ θ_p` embeds into `U(T)` at `q`. The conjugate self-duality of `π` gives
`τ_p ∘ θ_p ≅ τ_q`, so `τ_q` is a local constituent of both `T` and `U(T)` at `q`. Strong
multiplicity one then gives `U(T) ≅ T` isometrically, and composing, `T ∘ θ ≅ T`. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Shimura Langlands.Automorphic
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

/-- **Transport of a local constituent along an automorphism.** Let `θ` be an automorphism of
`G(𝔸_F)` carrying the copy of `G(F_q)` to the copy of `G(F_p)` by `θ_{pq}`, and let
`Φ : ρ ∘ θ ≅ ρ'`. If `τ_p` is a local constituent of `ρ` at `p` and `τ_p ∘ θ_{pq} ≅ τ_q` with
`τ_q` irreducible and admissible, then `τ_q` is a local constituent of `ρ'` at `q`. -/
theorem isFiniteConstituent_of_equiv_comp {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {ρ : Representation ℂ (AdelicGroupPoints F G) V}
    {ρ' : Representation ℂ (AdelicGroupPoints F G) V'}
    (θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G)
    (Φ : Representation.Equiv (ρ.comp θ.toMonoidHom) ρ')
    {p q : Langlands.Global.FinitePlace F}
    (θpq : PlaceGroupPoints F G (.inr q) ≃* PlaceGroupPoints F G (.inr p))
    (hθ : ∀ g, θ (AdelicGroupPoints.ofPlace F G (.inr q) g) =
      AdelicGroupPoints.ofPlace F G (.inr p) (θpq g))
    {Xp Xq : ModuleCat ℂ} {τp : Representation ℂ (PlaceGroupPoints F G (.inr p)) Xp}
    {τq : Representation ℂ (PlaceGroupPoints F G (.inr q)) Xq}
    (ψ : Representation.Equiv (τp.comp θpq.toMonoidHom) τq)
    (hp : IsFiniteConstituent ρ p Xp τp) (hIq : τq.IsIrreducible) (hAq : IsAdmissible τq) :
    IsFiniteConstituent ρ' q Xq τq := by
  obtain ⟨-, -, f, hf⟩ := hp
  refine ⟨hIq, hAq, ⟨Φ.toLinearMap ∘ₗ f.toLinearMap ∘ₗ ψ.symm.toLinearMap, fun g => ?_⟩, ?_⟩
  · refine LinearMap.ext fun x => ?_
    have h1 := representationEquiv_apply_apply ψ.symm g x
    have h2 : f (τp (θpq g) (ψ.symm x)) =
        ρ (AdelicGroupPoints.ofPlace F G (.inr p) (θpq g)) (f (ψ.symm x)) :=
      LinearMap.congr_fun (f.isIntertwining' (θpq g)) (ψ.symm x)
    have h3 := representationEquiv_apply_apply Φ (AdelicGroupPoints.ofPlace F G (.inr q) g)
      (f (ψ.symm x))
    change Φ (f (ψ.symm (τq g x))) =
      ρ' (AdelicGroupPoints.ofPlace F G (.inr q) g) (Φ (f (ψ.symm x)))
    rw [h1]
    change Φ (f (τp (θpq g) (ψ.symm x))) = _
    rw [h2]
    rw [← hθ]
    exact h3
  · exact Φ.injective.comp (hf.comp ψ.symm.injective)

section Division

variable {E₀ E A : Type} [Field E₀] [NumberField E₀] [IsTotallyReal E₀]
  [Field E] [NumberField E] [IsTotallyComplex E] [IsCMField E]
  [Algebra E₀ E] [Algebra.IsQuadraticExtension E₀ E] [CompactSpace (AdeleQuotient E)]
  [Ring A] [Algebra E₀ A] [Algebra E A] [IsScalarTower E₀ E A]
  [Algebra E₀ (Adeles E)] [IsScalarTower E₀ E (Adeles E)]

local notation "Gd" => divisionGroup (E := E) (A := A)

private local instance {m : ℕ} : AddCommGroup (RationalInvariantFunctions E m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (ContinuousRationalFunctions E m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (FiniteSmoothRationalFunctions E m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} : AddCommGroup (AutomorphicForms E m) :=
  Submodule.addCommGroup _
private local instance {m : ℕ} {p : Langlands.Global.FinitePlace E}
    (π : LocalRealization E m p) : AddCommGroup π.Space :=
  Submodule.addCommGroup _

omit [NumberField E₀] [CompactSpace (AdeleQuotient E)] [Algebra E₀ (Adeles E)]
  [IsScalarTower E₀ E (Adeles E)] in
/-- The conjugation of the CM extension `E/E₀` is the complex conjugation of the CM field `E`. -/
theorem cmConjugation_toRingEquiv_eq_fieldConj :
    (cmConjugation E₀ E).toRingEquiv = CMConjugation.fieldConj E := by
  ext x
  delta cmConjugation
  rfl

omit [NumberField E₀] [CompactSpace (AdeleQuotient E)] [Algebra E₀ (Adeles E)]
  [IsScalarTower E₀ E (Adeles E)] in
/-- Conjugation of finite places of `E` is an involution. -/
theorem conjFinitePlace_conjFinitePlace (q : Langlands.Global.FinitePlace E) :
    conjFinitePlace E₀ (conjFinitePlace E₀ q) = q := by
  show finitePlaceEquiv (cmConjugation E₀ E).toRingEquiv
    (finitePlaceEquiv (cmConjugation E₀ E).toRingEquiv q) = q
  rw [cmConjugation_toRingEquiv_eq_fieldConj]
  exact CMConjugation.finitePlaceComplexConj_involutive q

omit [IsTotallyComplex E] [Algebra E₀ (Adeles E)] [IsScalarTower E₀ E (Adeles E)] in
/-- The conjugate-place comparison `π_p ∘ α ≅ π_q ∘ ι` of
`Langlands.Global.Harris.nonempty_equiv_localComponent_conjPlace`, for any ring automorphism `c`
of `E` equal to its complex conjugation with `α` written as the
entrywise map `Matrix.GeneralLinearGroup.map`. -/
theorem nonempty_equiv_localComponent_of_eq_fieldConj {r : ℕ}
    (S : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{0, 0} S)
    (hS : S.isoClass.IsConjugateSelfDual)
    (hP : ∀ p : Langlands.Global.FinitePlace E,
      (P.localComponent p).IsIrreducible ∧ (P.localComponent p).IsAdmissible)
    (p : Langlands.Global.FinitePlace E) (c : E ≃+* E) (hc : c = CMConjugation.fieldConj E) :
    Nonempty (Representation.Equiv
      ((P.localComponent p).representation.comp
        (Matrix.GeneralLinearGroup.map (finiteCompletionEquiv c p).toRingHom))
      ((P.localComponent (finitePlaceEquiv c p)).representation.comp
        (GeneralLinear.inverseTranspose (r + 1)
          (FiniteCompletion E (finitePlaceEquiv c p))).toMonoidHom)) := by
  subst hc
  have h := Langlands.Global.Harris.nonempty_equiv_localComponent_conjPlace S P hS p
    (hP p).1 (hP _).1 (hP _).2
  exact h.map fun Φ => Representation.Equiv.mk Φ.toLinearEquiv fun g => LinearMap.ext fun x =>
    representationEquiv_apply_apply Φ g x

omit [NumberField E₀] [Algebra E₀ (Adeles E)] [IsScalarTower E₀ E (Adeles E)] in
/-- The conjugate-place comparison `π_p ∘ α ≅ π_q ∘ ι`, `q = c(p)`, with `c` the conjugation
`cmConjugation E₀ E` of the CM extension `E/E₀`. -/
theorem nonempty_equiv_localComponent_cmConjugation {r : ℕ}
    (S : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{0, 0} S)
    (hS : S.isoClass.IsConjugateSelfDual)
    (hP : ∀ p : Langlands.Global.FinitePlace E,
      (P.localComponent p).IsIrreducible ∧ (P.localComponent p).IsAdmissible)
    (p : Langlands.Global.FinitePlace E) :
    Nonempty (Representation.Equiv
      ((P.localComponent p).representation.comp
        (Matrix.GeneralLinearGroup.map
          (finiteCompletionEquiv (cmConjugation E₀ E).toRingEquiv p).toRingHom))
      ((P.localComponent (conjFinitePlace E₀ p)).representation.comp
        (GeneralLinear.inverseTranspose (r + 1)
          (FiniteCompletion E (conjFinitePlace E₀ p))).toMonoidHom)) := by
  have h := nonempty_equiv_localComponent_of_eq_fieldConj S P hS hP p
    (cmConjugation E₀ E).toRingEquiv (cmConjugation_toRingEquiv_eq_fieldConj (E₀ := E₀))
  delta conjFinitePlace
  exact h

/-- **The local step.** Let `π` be a conjugate self-dual cuspidal representation with irreducible
admissible local components, `p` a finite place and `q = c(p)`. Let `ρ` and `ρ'` be
representations of `G(𝔸_E)` with `ρ ∘ θ ≅ ρ'`, `θ` Clozel's involution. If `τ_p` and `τ_q` are
local constituents of `ρ` at `p` and `q` agreeing in matrix charts with `π_p` and `π_q`, then
`τ_q` is a local constituent of `ρ'` at `q`. -/
theorem isFiniteConstituent_conjFinitePlace_of_equiv {r : ℕ}
    (D : CentralSimpleUnitaryData E₀ E A (r + 1)) [FiniteDimensional E A]
    (S : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{0, 0} S)
    (hS : S.isoClass.IsConjugateSelfDual)
    (hP : ∀ p : Langlands.Global.FinitePlace E,
      (P.localComponent p).IsIrreducible ∧ (P.localComponent p).IsAdmissible)
    {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {ρ : Representation ℂ (AdelicGroupPoints E Gd) V}
    {ρ' : Representation ℂ (AdelicGroupPoints E Gd) V'}
    (Φ : Representation.Equiv (ρ.comp (divisionAdelicInvolution D).toMonoidHom) ρ')
    (p : Langlands.Global.FinitePlace E) {Xp Xq : ModuleCat.{0} ℂ}
    {τp : Representation ℂ (PlaceGroupPoints E Gd (.inr p)) Xp}
    {τq : Representation ℂ (PlaceGroupPoints E Gd (.inr (conjFinitePlace E₀ p))) Xq}
    (hτp : IsFiniteConstituent ρ p Xp τp)
    (hsp : IsSplitLocalTransfer (A := A) p (ModuleCat.of ℂ (P.localComponent p).Space)
      (P.localComponent p).representation Xp τp)
    (hτq : IsFiniteConstituent ρ (conjFinitePlace E₀ p) Xq τq)
    (hsq : IsSplitLocalTransfer (A := A) (conjFinitePlace E₀ p)
      (ModuleCat.of ℂ (P.localComponent (conjFinitePlace E₀ p)).Space)
      (P.localComponent (conjFinitePlace E₀ p)).representation Xq τq) :
    IsFiniteConstituent ρ' (conjFinitePlace E₀ p) Xq τq := by
  have hπ := nonempty_equiv_localComponent_cmConjugation (E₀ := E₀) S P hS hP p
  obtain ⟨ψ⟩ := nonempty_equiv_comp_divisionLocalInvolution D p _ _ τp τq hsp hsq hπ
  exact isFiniteConstituent_of_equiv_comp (divisionAdelicInvolution D) Φ
    (divisionLocalInvolution D p) (divisionAdelicInvolution_ofPlace D p) ψ hτp hτq.1 hτq.2.1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Clozel's Corollary 3.4 from strong multiplicity one for the division group, in the
setting of `HarrisClozelInvolutionStabilityStatement`. -/
theorem isInvolutionStable_of_strongMultiplicityOne
    (hSMO : DivisionStrongMultiplicityOneStatement) {r : ℕ}
    (D : CentralSimpleUnitaryData E₀ E A (r + 1)) [FiniteDimensional E A]
    (hCST : CentralSplitTorusCharacterStatement.{0}) (hG : IsConnectedReductive Gd)
    (S : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{0, 0} S)
    (T : Subrepresentation (canonicalL2RightAction E Gd hCST hG))
    (hDiv : D.IsDivision) (hS : S.isoClass.IsConjugateSelfDual) (hT : IsClosedIrreducible T)
    (hP : ∀ p : Langlands.Global.FinitePlace E,
      (P.localComponent p).IsIrreducible ∧ (P.localComponent p).IsAdmissible)
    (hbad : ∃ bad : Finset (Langlands.Global.FinitePlace E),
      ∀ (p : Langlands.Global.FinitePlace E), p ∉ bad →
        ∃ (X : ModuleCat.{0} ℂ) (τ : Representation ℂ (PlaceGroupPoints E Gd (.inr p)) X),
          IsFiniteConstituent T.toRepresentation p X τ ∧
          IsSplitLocalTransfer (A := A) p (ModuleCat.of ℂ (P.localComponent p).Space)
            (P.localComponent p).representation X τ) :
    IsInvolutionStable D T.toRepresentation := by
  classical
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := E) (by
    rw [D.dimension]
    positivity)
  let θ := divisionAdelicInvolutionContinuous D
  have hθ : ∀ x, θ x ∈ canonicalRationalSubgroup E Gd ↔ x ∈ canonicalRationalSubgroup E Gd :=
    divisionAdelicInvolution_mem_canonicalRationalSubgroup_iff D hDiv
  have hper : ∀ x, (⇑θ)^[2] x = x := fun x => divisionAdelicInvolution_involutive D x
  let U := canonicalL2Automorphism θ hθ hCST hG two_ne_zero hper
  have hU : ∀ g f, U (canonicalL2RightAction E Gd hCST hG (divisionAdelicInvolution D g) f) =
      canonicalL2RightAction E Gd hCST hG g (U f) :=
    canonicalL2Automorphism_rightAction θ hθ hCST hG two_ne_zero hper
  let T' := Subrepresentation.mapIsometry (divisionAdelicInvolution D) U hU T
  have hT' : IsClosedIrreducible T' := isClosedIrreducible_mapIsometry _ U hU hT
  let V := mapIsometryEquiv (divisionAdelicInvolution D) U hU T
  have hV : Isometry V := isometry_mapIsometryEquiv _ U hU T
  obtain ⟨bad, hbad⟩ := hbad
  have key : ∀ p, p ∉ bad → conjFinitePlace E₀ p ∉ bad →
      ∃ (X X' : ModuleCat.{0} ℂ)
        (τ : Representation ℂ (PlaceGroupPoints E Gd (.inr (conjFinitePlace E₀ p))) X)
        (τ' : Representation ℂ (PlaceGroupPoints E Gd (.inr (conjFinitePlace E₀ p))) X'),
        IsFiniteConstituent T'.toRepresentation (conjFinitePlace E₀ p) X τ ∧
        IsFiniteConstituent T.toRepresentation (conjFinitePlace E₀ p) X' τ' ∧
        Nonempty (Representation.Equiv τ τ') := by
    intro p hp hcp
    obtain ⟨Xp, τp, hτp, hsp⟩ := hbad p hp
    obtain ⟨Xq, τq, hτq, hsq⟩ := hbad _ hcp
    exact ⟨Xq, Xq, τq, τq,
      isFiniteConstituent_conjFinitePlace_of_equiv D S P hS hP V p hτp hsp hτq hsq,
      hτq, ⟨Representation.Equiv.refl _⟩⟩
  obtain ⟨W, hW⟩ := hSMO E A D.central hDiv hCST hG T' T hT' hT
    ⟨bad ∪ bad.image (conjFinitePlace E₀), fun q hq => by
      have hcc : conjFinitePlace E₀ (conjFinitePlace E₀ q) = q := conjFinitePlace_conjFinitePlace q
      have h1 : q ∉ bad := fun h => hq (Finset.mem_union_left _ h)
      have h2 : conjFinitePlace E₀ q ∉ bad := fun h =>
        hq (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, hcc⟩))
      have h := key (conjFinitePlace E₀ q) h2 (by rwa [hcc])
      rw [hcc] at h
      exact h⟩
  exact ⟨V.trans W, hW.comp hV⟩

end Division

/-- **Reduction of Clozel's Corollary 3.4 to strong multiplicity one.** Strong multiplicity one
for the unit group of a central division algebra over a totally complex field
(`DivisionStrongMultiplicityOneStatement`, Badulescu 2008, Theorem 5.1(c)) implies the
involution stability of the Harris division transfer (`HarrisClozelInvolutionStabilityStatement`,
Clozel 1991, Corollary 3.4). -/
def HarrisClozelInvolutionStabilityReductionStatement : Prop :=
  DivisionStrongMultiplicityOneStatement → HarrisClozelInvolutionStabilityStatement

theorem harrisClozelInvolutionStabilityReduction :
    HarrisClozelInvolutionStabilityReductionStatement := by
  intro hSMO E₀ E A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r D
  let : FiniteDimensional E A := D.finite
  intro G hCST hG S P T hDiv hS hT hP hbad
  exact isInvolutionStable_of_strongMultiplicityOne hSMO D hCST hG S P T hDiv hS hT hP hbad

end Langlands.Shimura.HarrisClozel
