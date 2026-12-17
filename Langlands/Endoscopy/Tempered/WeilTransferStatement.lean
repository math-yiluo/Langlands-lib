import Langlands.Theta.WeilIndex.OneDimensional

/-! # The Weil-index comparison in regular nilpotent transfer

AGIKMS, Appendix D.3, pp. 185–188. This is the reduction with the two
splitting identities and Kottwitz's formula displayed as inputs.
-/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField Theta

/-- The character whose Gauss integral occurs in the Fourier transfer constant. -/
def halfDiagonal {F V : Type*} [Field F] [TopologicalSpace F] [AddCommGroup V]
    [Module F V] (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F V) : V → ℂ :=
  fun x => ψ.complex (β x x / 2)

/-- Fourier transfer from the primed algebra to the unprimed algebra. -/
def fourierTransferFactor {F V V' : Type*} [Field F] [TopologicalSpace F]
    [AddCommGroup V] [TopologicalSpace V] [Module F V]
    [AddCommGroup V'] [TopologicalSpace V'] [Module F V']
    (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F V)
    (β' : LinearMap.BilinForm F V') : ℂ :=
  weilIndex (halfDiagonal ψ β) / weilIndex (halfDiagonal ψ β')

/-- The quotient at related strongly regular elements times the pairing of
    the orbit invariant with the endoscopic element. -/
def normalizedNilpotentFactor (whittakerDelta oppositeDelta pairing : ℂ) : ℂ :=
  whittakerDelta / oppositeDelta * pairing

/-- The norm plane character over the field of the unordered root pair. -/
def normPlaneCharacter {K : Type} [Field K] [TopologicalSpace K]
    (χ : UnitaryAdditiveCharacter K) (d : Kˣ) (x : K × K) : ℂ :=
  χ.complex (x.1 ^ 2 - (d : K) * x.2 ^ 2)

/-- Presentations of the canonical and rescaled characters with the product
    of quadratic signs. Different planes may be over different fields. -/
inductive RootRescaling : ∀ {X : Type} [AddCommGroup X] [TopologicalSpace X],
    (X → ℂ) → (X → ℂ) → ℤˣ → Prop where
  | same {X : Type} [AddCommGroup X] [TopologicalSpace X] {f : X → ℂ}
      (hf : IsCharacterOfSecondDegree f) : RootRescaling f f 1
  | plane {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K] [NeZero (2 : K)]
      (χ : UnitaryAdditiveCharacter K) (d b : Kˣ) :
      RootRescaling (normPlaneCharacter χ d) (normPlaneCharacter (χ.scale b) d)
        (hilbertSymbol K d b)
  | orthogonal {X Y : Type} [AddCommGroup X] [TopologicalSpace X]
      [IsTopologicalAddGroup X] [LocallyCompactSpace X] [SecondCountableTopology X]
      [CompactOpenExhaustion X] [AddCommGroup Y] [TopologicalSpace Y]
      [IsTopologicalAddGroup Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
      [CompactOpenExhaustion Y] {f g : X → ℂ} {f' g' : Y → ℂ} {a b : ℤˣ}
      (hx : RootRescaling f g a) (hy : RootRescaling f' g' b) :
      RootRescaling (fun p : X × Y => f p.1 * f' p.2) (fun p => g p.1 * g' p.2) (a * b)
  | coordinates {X Y : Type} [AddCommGroup X] [TopologicalSpace X]
      [IsTopologicalAddGroup X] [LocallyCompactSpace X] [SecondCountableTopology X]
      [CompactOpenExhaustion X] [T2Space X] [AddCommGroup Y] [TopologicalSpace Y]
      [IsTopologicalAddGroup Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
      [CompactOpenExhaustion Y] [T2Space Y] {f g : Y → ℂ} {a : ℤˣ}
      (e e' : X ≃ₜ+ Y) (h : RootRescaling f g a) :
      RootRescaling (fun x => f (e x)) (fun x => g (e' x)) a

/-- Root-space part of the comparison. -/
def RootRescalingLaw : Prop :=
  ∀ {X : Type} [AddCommGroup X] [TopologicalSpace X] {f g : X → ℂ} {a : ℤˣ},
    RootRescaling f g a → IsCharacterOfSecondDegree f ∧ IsCharacterOfSecondDegree g ∧
      weilIndex g = weilIndex f * ((a : ℤ) : ℂ)

/-- The cancellation in D.3.1 and D.3.2. `S` models the common torus Lie
    algebra of two transferring tori. The three epsilon functions correspond
    to the transferred torus and the two minimal Levi tori, respectively. -/
def WeilTransferStatement : Prop := RootRescalingLaw ∧
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {V V' S R R' : Type}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
    [IsModuleTopology F V]
    [AddCommGroup V'] [Module F V'] [FiniteDimensional F V'] [TopologicalSpace V']
    [IsModuleTopology F V']
    [AddCommGroup S] [Module F S] [FiniteDimensional F S] [TopologicalSpace S]
    [IsModuleTopology F S]
    [AddCommGroup R] [Module F R] [FiniteDimensional F R] [TopologicalSpace R]
    [IsModuleTopology F R]
    [AddCommGroup R'] [Module F R'] [FiniteDimensional F R'] [TopologicalSpace R']
    [IsModuleTopology F R']
    (β : LinearMap.BilinForm F V) (β' : LinearMap.BilinForm F V')
    (qS : QuadraticForm F S) (q Q : QuadraticForm F R) (q' Q' : QuadraticForm F R')
    (e : V ≃ₜ+ S × R) (e' : V' ≃ₜ+ S × R') (common extra : ℤˣ)
    (εS εT εT' : UnitaryAdditiveCharacter F → ℂˣ) (Δw Δs Δopp : ℂ),
    qS.polarBilin.SeparatingLeft →
    (∀ x, β x x / 2 = qS (e x).1 + q (e x).2) →
    (∀ x, β' x x / 2 = qS (e' x).1 + q' (e' x).2) →
    RootRescaling (fun x => ψ.complex (Q x)) (fun x => ψ.complex (q x)) (common * extra) →
    RootRescaling (fun x => ψ.complex (Q' x)) (fun x => ψ.complex (q' x)) common →
    Δopp ≠ 0 → Δw = (εT ψ : ℂ) / (εT' ψ : ℂ) * Δs →
    Δs = ((extra : ℤ) : ℂ) * Δopp →
    let γ := weilIndex (fun x => ψ.complex (Q x))
    let γ' := weilIndex (fun x => ψ.complex (Q' x))
    let c := fourierTransferFactor ψ β β' * normalizedNilpotentFactor Δw Δopp 1
    c = γ / γ' * ((εT ψ : ℂ) / (εT' ψ : ℂ)) ∧
      (γ = (εS ψ : ℂ) / (εT ψ : ℂ) → γ' = (εS ψ : ℂ) / (εT' ψ : ℂ) → c = 1)

end Langlands.Endoscopy.Tempered
