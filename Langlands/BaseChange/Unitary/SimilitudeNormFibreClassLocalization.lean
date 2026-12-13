import Langlands.BaseChange.Unitary.SimilitudeNormFibreCohomologyCoordinates

/-! # Localization of conjugacy classes in a similitude norm fibre -/

noncomputable section

set_option autoImplicit false

open NumberField Langlands.TraceFormula
open scoped Classical

namespace Langlands.BaseChange.Unitary

section Classes

variable {X : Type} [Group X] (Γ : Subgroup X) (θ : X →* X) (p : X → Prop)

/-- The rational classes in the stable family specified by `p`. -/
abbrev SimilitudeRationalClasses :=
  Quotient (similitudeTwistedClassSetoid Γ θ fun x => x ∈ Γ ∧ p x)

/-- Localization is induced by viewing a rational conjugator as adelic. -/
def similitudeClassLocalization :
    SimilitudeRationalClasses Γ θ p → Quotient (similitudeTwistedClassSetoid ⊤ θ p) :=
  Quotient.map (fun x => ⟨x.val, x.property.2⟩) fun _ _ h => by
    obtain ⟨c, _, hc⟩ := h
    exact ⟨c, Subgroup.mem_top c, hc⟩

/-- Rational lifts of a class are the fibre of the localization on classes. -/
def similitudeRationalLiftsEquivClassLocalization (x : X) (hx : p x)
    (hstable : ∀ {y : X}, IsTwistedConjugate ⊤ θ x y → p y) :
    SimilitudeRationalLifts Γ θ x ≃
      {q // similitudeClassLocalization Γ θ p q = Quotient.mk _ ⟨x, hx⟩} := by
  let e : {y : X // y ∈ Γ ∧ IsTwistedConjugate ⊤ θ x y} ≃
      {y : {y : X // y ∈ Γ ∧ p y} // IsTwistedConjugate ⊤ θ x y.val} :=
    { toFun := fun y => ⟨⟨y.val, y.property.1, hstable y.property.2⟩, y.property.2⟩
      invFun := fun y => ⟨y.val.val, y.val.property.1, y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e' : SimilitudeRationalLifts Γ θ x ≃ Quotient
      ((similitudeTwistedClassSetoid Γ θ (fun y => y ∈ Γ ∧ p y)).comap
        (Subtype.val : {y : {y : X // y ∈ Γ ∧ p y} // IsTwistedConjugate ⊤ θ x y.val} → _)) :=
    Quotient.congr e (fun _ _ => Iff.rfl)
  refine e'.trans ?_
  refine (Equiv.subtypeQuotientEquivQuotientSubtype _
    (fun q => similitudeClassLocalization Γ θ p q = Quotient.mk _ ⟨x, hx⟩)
    (fun y => ?_) (fun _ _ => Iff.rfl)).symm
  change IsTwistedConjugate ⊤ θ x y.val ↔
    Quotient.mk (similitudeTwistedClassSetoid ⊤ θ p) ⟨y.val, y.property.2⟩ =
      Quotient.mk _ ⟨x, hx⟩
  exact ⟨fun h => Quotient.sound h.symm, fun h => (Quotient.exact h).symm⟩

end Classes

section Coordinates

variable {X : Type} [Group X] {Γ : Subgroup X} {θ : X →* X} {p : X → Prop}
  {k K P M : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [Field P] [NumberField P] [Algebra k K] [Algebra K P] [FiniteDimensional K P]
  [Field M] [NumberField M] [Algebra k M] [Algebra.IsQuadraticExtension k M] {n l : ℕ}

/-- Injective orbit coordinates compatible with localization on norm quotients.
The realization condition expresses that a rational coordinate occurs whenever
its localization is admissible. -/
structure SimilitudeClassNormCoordinates (a : SimilitudeNormCohomologyMaps k K P M n l)
    (Γ : Subgroup X) (θ : X →* X) (p : X → Prop) where
  rational : SimilitudeRationalClasses Γ θ p → SimilitudeRationalNormCohomology k K P
  adelic : Quotient (similitudeTwistedClassSetoid ⊤ θ p) → SimilitudeAdelicNormCohomology k K P
  rational_injective : Function.Injective rational
  adelic_injective : Function.Injective adelic
  commutes : ∀ q, a.localization (rational q) = adelic (similitudeClassLocalization Γ θ p q)
  realize : ∀ q r, a.localization r = adelic q → r ∈ Set.range rational

namespace SimilitudeClassNormCoordinates

variable {a : SimilitudeNormCohomologyMaps k K P M n l}
  (C : SimilitudeClassNormCoordinates a Γ θ p)

/-- The fibre of actual class localization is identified with the corresponding
fibre of localization in norm coordinates. -/
def fibreEquiv (q : Quotient (similitudeTwistedClassSetoid ⊤ θ p)) :
    {s // similitudeClassLocalization Γ θ p s = q} ≃
      {r // a.localization r = C.adelic q} := by
  let f (s : {s // similitudeClassLocalization Γ θ p s = q}) :
      {r // a.localization r = C.adelic q} :=
    ⟨C.rational s.val, (C.commutes s.val).trans (congrArg C.adelic s.property)⟩
  apply Equiv.ofBijective f
  constructor
  · intro s t h
    exact Subtype.ext (C.rational_injective (congrArg Subtype.val h))
  · rintro ⟨r, hr⟩
    obtain ⟨s, rfl⟩ := C.realize q r hr
    have hs := C.adelic_injective ((C.commutes s).symm.trans hr)
    exact ⟨⟨s, hs⟩, rfl⟩

/-- The orbit coordinates count rational classes over an adelic class by
the norm localization kernel when the obstruction vanishes. -/
theorem rationalLifts_count (x : X) (hx : p x)
    (hstable : ∀ {y : X}, IsTwistedConjugate ⊤ θ x y → p y) :
    Nonempty (SimilitudeRationalLifts Γ θ x ≃ Fin
      (if SimilitudeTorus.normObstructionQuotient k K P (C.adelic (Quotient.mk _ ⟨x, hx⟩)) = 1
        then Nat.card a.localization.ker else 0)) := by
  classical
  obtain ⟨e⟩ := SimilitudeTorus.localizationFibre_count k K P a
    (C.adelic (Quotient.mk _ ⟨x, hx⟩))
  exact ⟨(similitudeRationalLiftsEquivClassLocalization Γ θ p x hx hstable).trans
    ((C.fibreEquiv _).trans e)⟩

end SimilitudeClassNormCoordinates

end Coordinates

end Langlands.BaseChange.Unitary
